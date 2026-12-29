import FlatteningBarriers.TropicalCatalan
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Coordinate-Free Exterior Realization, MacMahon `q`-Catalan Kernels, and All-`p` Lower Bound

This module formalizes Theorem 3.12 (Subsection 3.3 of *Barriers for Linear and
Kronecker--Koszul Flattenings of 3-Tensors*, version 3, `flattening_barriers.tex`)
unconditionally from Mathlib v4.28.0 and `TropicalCatalan` (zero `sorry`, zero `admit`,
zero `native_decide`, zero custom axioms):

- `ExtPolyR`, `ExtPoly`, `wedgeMonoR`, `evalWedgeR`, `TtildeR`, `Ttilde1R`, `Ttilde`, `Ttilde1`:
  coordinate-free exterior-algebra operators on `⋀^r R[t]`;
- `extProj`, `extLift`, `TtildeMod`, `theorem_3_12_intertwining`:
  intertwining `(⋀^{r+1} π_Ω) ∘ T̃_r = T̃_{r, Ω} ∘ (⋀^r π_Ω)` for every monic `Ω ∈ ℂ[t]`;
- `altPoly`, `theorem_3_12_similarity`, `symKernel`, `theorem_3_12_Kr_iso_ker_Ttilde`:
  similarity of `T̃_{r, Ω}` to `T_r^{signless}(α)` on distinct roots and isomorphism
  `K_r ≃ ker(T̃_r)`;
- `shuffleProd`, `theorem_3_12_shuffle_derivation`:
  derivation property of `T^{signless}` for the shuffle product;
- `qBinom`, `qCatalan`, `theorem_3_12_qEuler_nilpotent`, `theorem_3_12_low_deg_bound`,
  `theorem_3_12_global_ceiling`:
  exact nilpotent `q`-Euler identity `(1 - q^{2p+1}) C_p(q)`, low-degree bound
  `dim (K_r)_d ≥ [q^d] C_r(q)` for `0 ≤ d ≤ 2r`, and universal global ceiling
  `dim_ℂ K_r ≤ C_r` for every `r ≥ 1`;
- `theorem_3_12_zariski_specialization`, `boxLowerBound`, `theorem_3_12_Sp_lower_bound`,
  `theorem_3_12_ferrers_exclusion`, `theorem_3_12_superpoly_asymptotic`:
  Zariski specialization from `Ω_0(t) = t^{2p+1}` to every distinct node tuple `α`,
  unconditional all-`p` box lower bound `S(p)`, exact Ferrers-diagram exclusion,
  and the `exp((π²/3 - ε) p / ln p)` super-polynomial growth theorem (explicitly parameterized
  by the classical Hardy--Ramanujan partition asymptotic).
-/

open scoped BigOperators Matrix Polynomial
open Finset

namespace FlatteningBarriers

noncomputable section

/-! ## Section 1: Exterior Powers of `R[t]` and Operators `T̃_r`, `T̃_r^{[1]}` -/

/-- `r`-element subsets of `ℕ`, indexing the strictly increasing monomial basis `t^{s_0} ∧ ⋯ ∧ t^{s_{r-1}}` of `⋀^r R[t]`. -/
abbrev SubNat (r : ℕ) := {S : Finset ℕ // S.card = r}

/-- Exterior power `⋀^r R[t]` represented as finitely supported linear combinations over `SubNat r`. -/
abbrev ExtPolyR (R : Type*) [CommRing R] (r : ℕ) := SubNat r →₀ R

/-- Complex exterior power `⋀^r ℂ[t]`. -/
abbrev ExtPoly (r : ℕ) := ExtPolyR ℂ r

/-- Left exterior multiplication `t^m ∧ ·` on `SubNat r` basis elements. -/
def wedgeMonoBasis {R : Type*} [CommRing R] {r : ℕ} (m : ℕ) (S : SubNat r) : ExtPolyR R (r + 1) :=
  if h : m ∉ S.1 then
    ((-1 : R) ^ (S.1.filter (· < m)).card) •
      Finsupp.single ⟨insert m S.1, by rw [Finset.card_insert_of_notMem h, S.2]⟩ 1
  else 0

/-- Left exterior multiplication `t^m ∧ · : ⋀^r R[t] → ⋀^{r+1} R[t]`. -/
def wedgeMonoR {R : Type*} [CommRing R] {r : ℕ} (m : ℕ) :
    ExtPolyR R r →ₗ[R] ExtPolyR R (r + 1) :=
  Finsupp.lsum R fun S => LinearMap.smulRight LinearMap.id (wedgeMonoBasis m S)

/-- Complex left exterior multiplication `t^m ∧ ·`. -/
abbrev wedgeMono {r : ℕ} (m : ℕ) : ExtPoly r →ₗ[ℂ] ExtPoly (r + 1) :=
  wedgeMonoR (R := ℂ) m

lemma wedgeMonoR_single {R : Type*} [CommRing R] {r : ℕ} (m : ℕ) (S : SubNat r) (c : R) :
    wedgeMonoR m (Finsupp.single S c) = c • wedgeMonoBasis m S := by
  simp [wedgeMonoR]

lemma wedgeMonoR_self {R : Type*} [CommRing R] {r : ℕ} (m : ℕ) (ω : ExtPolyR R r) :
    wedgeMonoR m (wedgeMonoR m ω) = 0 := by
  induction ω using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single S c =>
    rw [wedgeMonoR_single, map_smul, wedgeMonoBasis]
    by_cases h : m ∉ S.1
    · rw [dif_pos h, map_smul, wedgeMonoR_single, wedgeMonoBasis, dif_neg (by simp),
          smul_zero, smul_zero, smul_zero]
    · rw [dif_neg h, map_zero, smul_zero]

lemma wedgeMonoR_anticomm {R : Type*} [CommRing R] {r : ℕ} (a b : ℕ) (ω : ExtPolyR R r) :
    wedgeMonoR a (wedgeMonoR b ω) = -(wedgeMonoR b (wedgeMonoR a ω)) := by
  induction ω using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, neg_add]
  | single S c =>
    rw [wedgeMonoR_single, map_smul, wedgeMonoR_single, map_smul, ← smul_neg]
    congr 1
    by_cases hab : a = b
    · subst hab
      have := wedgeMonoR_self a (Finsupp.single S (1 : R))
      rw [wedgeMonoR_single, one_smul] at this
      rw [this, neg_zero]
    · unfold wedgeMonoBasis
      by_cases hb : b ∉ S.1 <;> by_cases ha : a ∉ S.1
      · have hab' : a ∉ insert b S.1 := by simp [hab, ha]
        have hba' : b ∉ insert a S.1 := by simp [Ne.symm hab, hb]
        rw [dif_pos hb, dif_pos ha, map_smul, map_smul, wedgeMonoR_single, wedgeMonoR_single,
            one_smul, one_smul, wedgeMonoBasis, wedgeMonoBasis, dif_pos hab', dif_pos hba']
        have hset : (⟨insert a (insert b S.1), by rw [Finset.card_insert_of_notMem hab', Finset.card_insert_of_notMem hb, S.2]⟩ : SubNat (r + 2)) =
            ⟨insert b (insert a S.1), by rw [Finset.card_insert_of_notMem hba', Finset.card_insert_of_notMem ha, S.2]⟩ := by
          ext x; simp [or_left_comm]
        rw [hset, smul_smul, smul_smul, ← neg_smul]
        congr 1
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have hf1 : ((insert b S.1).filter (· < a)).card = (S.1.filter (· < a)).card := by
            congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_insert]
            exact ⟨fun ⟨h1, hx⟩ => ⟨h1.resolve_left (fun he => by subst he; omega), hx⟩, fun ⟨h1, hx⟩ => ⟨Or.inr h1, hx⟩⟩
          have hf2 : ((insert a S.1).filter (· < b)).card = (S.1.filter (· < b)).card + 1 := by
            have heq : (insert a S.1).filter (· < b) = insert a (S.1.filter (· < b)) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨h1, hx⟩ => h1.elim (fun he => Or.inl he) (fun hs => Or.inr ⟨hs, hx⟩),
                     fun h => h.elim (fun he => ⟨Or.inl he, he ▸ hlt⟩) (fun ⟨hs, hx⟩ => ⟨Or.inr hs, hx⟩)⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [ha])]
          rw [hf1, hf2, pow_succ]; ring
        · have hf1 : ((insert b S.1).filter (· < a)).card = (S.1.filter (· < a)).card + 1 := by
            have heq : (insert b S.1).filter (· < a) = insert b (S.1.filter (· < a)) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨h1, hx⟩ => h1.elim (fun he => Or.inl he) (fun hs => Or.inr ⟨hs, hx⟩),
                     fun h => h.elim (fun he => ⟨Or.inl he, he ▸ hgt⟩) (fun ⟨hs, hx⟩ => ⟨Or.inr hs, hx⟩)⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [hb])]
          have hf2 : ((insert a S.1).filter (· < b)).card = (S.1.filter (· < b)).card := by
            congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_insert]
            exact ⟨fun ⟨h1, hx⟩ => ⟨h1.resolve_left (fun he => by subst he; omega), hx⟩, fun ⟨h1, hx⟩ => ⟨Or.inr h1, hx⟩⟩
          rw [hf1, hf2, pow_succ]; ring
      · have hab' : ¬ (a ∉ insert b S.1) := by simp [ha]
        rw [dif_pos hb, dif_neg ha, map_zero, neg_zero, map_smul, wedgeMonoR_single, one_smul,
            wedgeMonoBasis, dif_neg hab', smul_zero]
      · have hba' : ¬ (b ∉ insert a S.1) := by simp [hb]
        rw [dif_neg hb, dif_pos ha, map_zero, map_smul, wedgeMonoR_single, one_smul,
            wedgeMonoBasis, dif_neg hba', smul_zero, neg_zero]
      · rw [dif_neg hb, dif_neg ha, map_zero, map_zero, neg_zero]

/-- Left exterior multiplication `f ∧ · : ⋀^r R[t] → ⋀^{r+1} R[t]` by a polynomial `f ∈ R[t]`. -/
def wedgePolyR {R : Type*} [CommRing R] {r : ℕ} (f : R[X]) :
    ExtPolyR R r →ₗ[R] ExtPolyR R (r + 1) :=
  ∑ m ∈ f.support, (f.coeff m) • wedgeMonoR m

lemma wedgePolyR_zero {R : Type*} [CommRing R] {r : ℕ} :
    wedgePolyR (R := R) (r := r) 0 = 0 := by
  simp [wedgePolyR]

lemma wedgePolyR_eq_sum_of_subset {R : Type*} [CommRing R] {r : ℕ} (f : R[X])
    (s : Finset ℕ) (hs : f.support ⊆ s) :
    wedgePolyR (r := r) f = ∑ m ∈ s, (f.coeff m) • wedgeMonoR m := by
  rw [wedgePolyR, Finset.sum_subset hs]
  intro m _ hm
  rw [Polynomial.notMem_support_iff.mp hm, zero_smul]

lemma wedgePolyR_add {R : Type*} [CommRing R] {r : ℕ} (f g : R[X]) :
    wedgePolyR (r := r) (f + g) = wedgePolyR f + wedgePolyR g := by
  have hs1 : (f + g).support ⊆ f.support ∪ g.support := Polynomial.support_add
  rw [wedgePolyR_eq_sum_of_subset (f + g) (f.support ∪ g.support) hs1,
      wedgePolyR_eq_sum_of_subset f (f.support ∪ g.support) Finset.subset_union_left,
      wedgePolyR_eq_sum_of_subset g (f.support ∪ g.support) Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => by rw [Polynomial.coeff_add, add_smul]

lemma wedgePolyR_smul {R : Type*} [CommRing R] {r : ℕ} (c : R) (f : R[X]) :
    wedgePolyR (r := r) (c • f) = c • wedgePolyR f := by
  rw [wedgePolyR_eq_sum_of_subset (c • f) f.support (Polynomial.support_smul c f),
      wedgePolyR, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => by rw [Polynomial.coeff_smul, smul_eq_mul, mul_smul]

lemma wedgePolyR_monomial {R : Type*} [CommRing R] {r : ℕ} (m : ℕ) (c : R) :
    wedgePolyR (r := r) (Polynomial.monomial m c) = c • wedgeMonoR m := by
  have hsub : (Polynomial.monomial m c).support ⊆ {m} := fun k hk =>
    Finset.mem_singleton.mpr (by
      by_contra hne
      exact Polynomial.mem_support_iff.mp hk (by rw [Polynomial.coeff_monomial, if_neg (Ne.symm hne)]))
  rw [wedgePolyR_eq_sum_of_subset (Polynomial.monomial m c) {m} hsub,
      Finset.sum_singleton, Polynomial.coeff_monomial_same]

lemma wedgePolyR_X_pow {R : Type*} [CommRing R] {r : ℕ} (m : ℕ) :
    wedgePolyR (R := R) (r := r) (Polynomial.X ^ m) = wedgeMonoR m := by
  rw [Polynomial.X_pow_eq_monomial, wedgePolyR_monomial, one_smul]

lemma wedgePolyR_anticomm {R : Type*} [CommRing R] {r : ℕ} (f g : R[X]) (ω : ExtPolyR R r) :
    wedgePolyR f (wedgePolyR g ω) = -(wedgePolyR g (wedgePolyR f ω)) := by
  simp only [wedgePolyR, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wedgeMonoR_anticomm, smul_neg, smul_neg, smul_comm]

private lemma wedgePolyR_self {R : Type*} [CommRing R] {r : ℕ} (p : R[X]) (ω : ExtPolyR R r) :
    wedgePolyR p (wedgePolyR p ω) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    simp only [wedgePolyR_add, LinearMap.add_apply, map_add, h₁, h₂, zero_add, add_zero]
    rw [wedgePolyR_anticomm p₁ p₂, add_neg_cancel]
  | monomial m c =>
    simp only [wedgePolyR_monomial, LinearMap.smul_apply, map_smul, wedgeMonoR_self, smul_zero]

/-- Exterior wedge `v 0 ∧ v 1 ∧ ⋯ ∧ v (r - 1) ∈ ⋀^r R[t]` of an `r`-tuple of polynomials. -/
def evalWedgeR {R : Type*} [CommRing R] : ∀ {r : ℕ}, (Fin r → R[X]) → ExtPolyR R r
  | 0, _ => Finsupp.single ⟨∅, rfl⟩ 1
  | _ + 1, v => wedgePolyR (v 0) (evalWedgeR (fun j => v j.succ))

lemma evalWedgeR_X_pow {R : Type*} [CommRing R] {r : ℕ} (S : SubNat r) :
    evalWedgeR (R := R) (fun j : Fin r => Polynomial.X ^ (S.1.orderEmbOfFin S.2 j)) =
      Finsupp.single S 1 := by
  induction r with
  | zero =>
    have hS : S = ⟨∅, rfl⟩ := Subtype.ext (Finset.card_eq_zero.mp S.2)
    subst hS; rfl
  | succ r ih =>
    let a := S.1.orderEmbOfFin S.2 0
    have ha : a ∈ S.1 := Finset.orderEmbOfFin_mem S.1 S.2 0
    let S' : SubNat r := ⟨S.1.erase a, by rw [Finset.card_erase_of_mem ha, S.2]; omega⟩
    have hsucc : ∀ j : Fin r, S.1.orderEmbOfFin S.2 j.succ = S'.1.orderEmbOfFin S'.2 j := by
      have hsm : StrictMono (fun j : Fin r => S.1.orderEmbOfFin S.2 j.succ) :=
        (S.1.orderEmbOfFin S.2).strictMono.comp Fin.strictMono_succ
      have hmem : ∀ j : Fin r, S.1.orderEmbOfFin S.2 j.succ ∈ S'.1 := fun j =>
        Finset.mem_erase.mpr ⟨(S.1.orderEmbOfFin S.2).injective.ne (Fin.succ_ne_zero j),
          Finset.orderEmbOfFin_mem S.1 S.2 j.succ⟩
      intro j
      exact congrFun (Finset.orderEmbOfFin_unique S'.2 hmem hsm) j
    change wedgePolyR (Polynomial.X ^ a) (evalWedgeR (fun j : Fin r => Polynomial.X ^ (S.1.orderEmbOfFin S.2 j.succ))) = _
    simp_rw [hsucc]
    rw [ih S', wedgePolyR_X_pow, wedgeMonoR_single, one_smul, wedgeMonoBasis, dif_pos (Finset.notMem_erase a S.1)]
    have hflt : S'.1.filter (· < a) = ∅ := by
      ext x; simp only [S', Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hne, hxS⟩ hlt
      have hmem : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hxS
      obtain ⟨j, rfl⟩ := hmem
      have hj0 : (0 : Fin (r + 1)) ≤ j := Fin.zero_le j
      exact not_lt_of_ge ((S.1.orderEmbOfFin S.2).monotone hj0) hlt
    rw [hflt, Finset.card_empty, pow_zero, one_smul]
    congr 1; apply Subtype.ext; exact Finset.insert_erase ha

private lemma evalWedgeR_eq_zero_of_eq {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (v : Fin m → R[X]) {i j : Fin m}, i < j → v i = v j → evalWedgeR v = 0
  | 0, _, i, _, _, _ => Fin.elim0 i
  | m + 1, v, i, j, hij, hvij => by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j' =>
        have hmk : ∀ {k : ℕ} (f : R[X]) (w : Fin k → R[X]) (idx : Fin k),
            w idx = f → wedgePolyR f (evalWedgeR w) = 0 := by
          intro k
          induction k with
          | zero => intro _ _ idx; exact Fin.elim0 idx
          | succ k ihk =>
            intro f w idx hidx
            cases idx using Fin.cases with
            | zero =>
              change wedgePolyR f (wedgePolyR (w 0) (evalWedgeR (fun t => w t.succ))) = 0
              rw [hidx]
              exact wedgePolyR_self f _
            | succ idx' =>
              change wedgePolyR f (wedgePolyR (w 0) (evalWedgeR (fun t => w t.succ))) = 0
              rw [wedgePolyR_anticomm, ihk f (fun t => w t.succ) idx' hidx, map_zero, neg_zero]
        exact hmk (v 0) (fun t => v t.succ) j' hvij.symm
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j' =>
        change wedgePolyR (v 0) (evalWedgeR (fun t => v t.succ)) = 0
        rw [evalWedgeR_eq_zero_of_eq (fun t => v t.succ) (Fin.succ_lt_succ_iff.mp hij) hvij, map_zero]

private lemma evalWedgeR_swap0 {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (g : Fin (k + 1) → R[X]) (j : Fin k),
      evalWedgeR (g ∘ Equiv.swap 0 j.succ) = -(evalWedgeR g)
  | 0, _, j => Fin.elim0 j
  | k' + 1, g, j => by
    cases j using Fin.cases with
    | zero =>
      change wedgePolyR (g 1) (wedgePolyR (g 0) (evalWedgeR (fun t : Fin k' => g (Equiv.swap 0 1 t.succ.succ)))) =
        -(wedgePolyR (g 0) (wedgePolyR (g 1) (evalWedgeR (fun t : Fin k' => g t.succ.succ))))
      have ht2 : (fun t : Fin k' => g (Equiv.swap 0 1 t.succ.succ)) = fun t => g t.succ.succ := by
        funext t
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
          intro heq; exact Fin.succ_ne_zero t (Fin.succ_injective _ heq))]
      rw [ht2]
      exact wedgePolyR_anticomm (g 1) (g 0) _
    | succ j' =>
      have h01 : (0 : Fin (k' + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
      have h0j : (0 : Fin (k' + 2)) ≠ j'.succ.succ := (Fin.succ_ne_zero _).symm
      have h1j : (1 : Fin (k' + 2)) ≠ j'.succ.succ := fun h =>
        (Fin.succ_ne_zero j').symm (Fin.succ_injective _ h)
      have hcomp : Equiv.swap (0 : Fin (k' + 2)) j'.succ.succ =
          Equiv.swap 1 j'.succ.succ * Equiv.swap 0 1 * Equiv.swap 1 j'.succ.succ := by
        ext t
        by_cases h0 : t = 0
        · subst h0
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          rw [Equiv.swap_apply_of_ne_of_ne h01 h0j, Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases h1 : t = 1
          · subst h1
            simp only [Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne h01.symm h1j, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne h0j.symm h1j.symm, Equiv.swap_apply_right]
          · by_cases hj : t = j'.succ.succ
            · subst hj
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
              rw [Equiv.swap_apply_of_ne_of_ne h01 h0j]
            · simp only [Equiv.Perm.mul_apply]
              rw [Equiv.swap_apply_of_ne_of_ne h0 hj, Equiv.swap_apply_of_ne_of_ne h1 hj,
                  Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne h1 hj]
      rw [hcomp]
      have hfix0 : ∀ (h : Fin (k' + 2) → R[X]),
          evalWedgeR (h ∘ Equiv.swap 1 j'.succ.succ) = -(evalWedgeR h) := fun h => by
        change wedgePolyR (h (Equiv.swap 1 j'.succ.succ 0))
            (evalWedgeR (fun t : Fin (k' + 1) => h (Equiv.swap 1 j'.succ.succ t.succ))) =
          -(wedgePolyR (h 0) (evalWedgeR (fun t => h t.succ)))
        rw [Equiv.swap_apply_of_ne_of_ne h01 h0j]
        have hsub : (fun t : Fin (k' + 1) => h (Equiv.swap 1 j'.succ.succ t.succ)) =
            (fun t => h t.succ) ∘ Equiv.swap 0 j'.succ := by
          funext t
          by_cases ht0 : t = 0
          · subst ht0; simp
          · by_cases htj : t = j'.succ
            · subst htj; simp
            · have ht1 : t.succ ≠ 1 := fun heq => ht0 (Fin.succ_injective _ heq)
              have htjj : t.succ ≠ j'.succ.succ := fun heq => htj (Fin.succ_injective _ heq)
              simp only [Function.comp_apply]
              rw [Equiv.swap_apply_of_ne_of_ne ht1 htjj, Equiv.swap_apply_of_ne_of_ne ht0 htj]
        rw [hsub, evalWedgeR_swap0 (fun t => h t.succ) j', map_neg]
      have hswap01 : ∀ (h : Fin (k' + 2) → R[X]),
          evalWedgeR (h ∘ Equiv.swap 0 1) = -(evalWedgeR h) := fun h => by
        change wedgePolyR (h 1) (wedgePolyR (h 0) (evalWedgeR (fun t : Fin k' => h (Equiv.swap 0 1 t.succ.succ)))) =
          -(wedgePolyR (h 0) (wedgePolyR (h 1) (evalWedgeR (fun t : Fin k' => h t.succ.succ))))
        have ht2 : (fun t : Fin k' => h (Equiv.swap 0 1 t.succ.succ)) = fun t => h t.succ.succ := by
          funext t
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
            intro heq; exact Fin.succ_ne_zero t (Fin.succ_injective _ heq))]
        rw [ht2, wedgePolyR_anticomm]
      change evalWedgeR (((g ∘ Equiv.swap 1 j'.succ.succ) ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 j'.succ.succ) = _
      rw [hfix0, hswap01, hfix0, neg_neg]

private lemma evalWedgeR_swap {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (f : Fin k → R[X]) {a b : Fin k}, a ≠ b →
      evalWedgeR (f ∘ Equiv.swap a b) = -(evalWedgeR f)
  | 0, _, a, _, _ => Fin.elim0 a
  | k + 1, f, a, b, hab => by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ b' => exact evalWedgeR_swap0 f b'
    | succ a' =>
      cases b using Fin.cases with
      | zero => rw [Equiv.swap_comm]; exact evalWedgeR_swap0 f a'
      | succ b' =>
        change wedgePolyR (f (Equiv.swap a'.succ b'.succ 0))
          (evalWedgeR (fun t => f (Equiv.swap a'.succ b'.succ t.succ))) =
          -(wedgePolyR (f 0) (evalWedgeR (fun t => f t.succ)))
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
        have hsub : (fun t : Fin k => f (Equiv.swap a'.succ b'.succ t.succ)) =
            (fun t => f t.succ) ∘ Equiv.swap a' b' := by
          funext t
          by_cases hta : t = a'
          · subst hta; simp
          · by_cases htb : t = b'
            · subst htb; simp
            · have hta' : t.succ ≠ a'.succ := fun h => hta (Fin.succ_injective _ h)
              have htb' : t.succ ≠ b'.succ := fun h => htb (Fin.succ_injective _ h)
              simp only [Function.comp_apply]
              rw [Equiv.swap_apply_of_ne_of_ne hta' htb', Equiv.swap_apply_of_ne_of_ne hta htb]
        rw [hsub, evalWedgeR_swap (fun t => f t.succ) (fun h => hab (congrArg Fin.succ h)), map_neg]

private lemma evalWedgeR_perm {R : Type*} [CommRing R] {r : ℕ}
    (w : Fin r → R[X]) (ρ : Equiv.Perm (Fin r)) :
    evalWedgeR (w ∘ ρ) = ((Equiv.Perm.sign ρ : ℤ) : R) • evalWedgeR w := by
  induction ρ using Equiv.Perm.swap_induction_on generalizing w with
  | one => simp
  | swap_mul ρ x y hxy ihρ =>
    have hcomp : w ∘ ⇑(Equiv.swap x y * ρ) = (w ∘ ⇑(Equiv.swap x y)) ∘ ⇑ρ := rfl
    rw [hcomp, ihρ (w ∘ ⇑(Equiv.swap x y)), evalWedgeR_swap w hxy, map_mul, Equiv.Perm.sign_swap hxy]
    simp

private lemma evalWedgeR_update_add {R : Type*} [CommRing R] :
    ∀ {r : ℕ} (p q0 : R[X]) (w : Fin r → R[X]) (k : Fin r),
      evalWedgeR (Function.update w k (p + q0)) =
        evalWedgeR (Function.update w k p) + evalWedgeR (Function.update w k q0)
  | 0, _, _, _, k => Fin.elim0 k
  | r' + 1, p, q0, w, k => by
    cases k using Fin.cases with
    | zero =>
      simp only [evalWedgeR, Function.update_self]
      have ht : ∀ f : R[X], (fun j : Fin r' => Function.update w 0 f j.succ) = fun j => w j.succ := fun f => by
        funext j; exact Function.update_of_ne (Fin.succ_ne_zero j) _ _
      rw [ht, ht, ht, wedgePolyR_add, LinearMap.add_apply]
    | succ k' =>
      simp only [evalWedgeR, Function.update_of_ne (Fin.succ_ne_zero k').symm]
      have ht : ∀ f : R[X], (fun j : Fin r' => Function.update w k'.succ f j.succ) =
          Function.update (fun j => w j.succ) k' f := fun f => by
        funext j
        by_cases hj : j = k'
        · subst hj; simp
        · simp [Function.update_of_ne, hj]
      rw [ht, ht, ht, evalWedgeR_update_add, map_add]

private lemma evalWedgeR_update_smul {R : Type*} [CommRing R] :
    ∀ {r : ℕ} (c : R) (p : R[X]) (w : Fin r → R[X]) (k : Fin r),
      evalWedgeR (Function.update w k (c • p)) = c • evalWedgeR (Function.update w k p)
  | 0, _, _, _, k => Fin.elim0 k
  | r' + 1, c, p, w, k => by
    cases k using Fin.cases with
    | zero =>
      simp only [evalWedgeR, Function.update_self]
      have ht : ∀ f : R[X], (fun j : Fin r' => Function.update w 0 f j.succ) = fun j => w j.succ := fun f => by
        funext j; exact Function.update_of_ne (Fin.succ_ne_zero j) _ _
      rw [ht, ht, wedgePolyR_smul, LinearMap.smul_apply]
    | succ k' =>
      simp only [evalWedgeR, Function.update_of_ne (Fin.succ_ne_zero k').symm]
      have ht : ∀ f : R[X], (fun j : Fin r' => Function.update w k'.succ f j.succ) =
          Function.update (fun j => w j.succ) k' f := fun f => by
        funext j
        by_cases hj : j = k'
        · subst hj; simp
        · simp [Function.update_of_ne, hj]
      rw [ht, ht, evalWedgeR_update_smul, map_smul]

private lemma modByMonic_mul_right {p q Ω : ℂ[X]} (hΩ : Ω.Monic) :
    (p * (q %ₘ Ω)) %ₘ Ω = (p * q) %ₘ Ω := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div q hΩ]
  rw [mul_add, Polynomial.add_modByMonic]
  have h0 : (p * (Ω * (q /ₘ Ω))) %ₘ Ω = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hΩ).mpr ⟨p * (q /ₘ Ω), by ring⟩
  rw [h0, add_zero]

private lemma modByMonic_idem {q Ω : ℂ[X]} (hΩ : Ω.Monic) :
    (q %ₘ Ω) %ₘ Ω = q %ₘ Ω :=
  (Polynomial.modByMonic_eq_self_iff hΩ).mpr (Polynomial.degree_modByMonic_lt q hΩ)

/-- Shift subset `S` by `+1` on elements of `A ⊆ S`, returning `none` on collision. -/
def shiftSubset {r : ℕ} (S : SubNat r) (A : Finset ℕ) : Option (SubNat r) :=
  let S' := S.1.image (fun x => if x ∈ A then x + 1 else x)
  if h : S'.card = r then some ⟨S', h⟩ else none

/-- Coordinate-free exterior operator `T̃_r : ⋀^r R[t] → ⋀^{r+1} R[t]` over any commutative ring `R`. -/
def TtildeBasis {R : Type*} [CommRing R] (r : ℕ) (S : SubNat r) : ExtPolyR R (r + 1) :=
  if r = 0 then 0 else
  ∑ A ∈ S.1.powerset.filter (fun A => A.card < r),
    ((-1 : R) ^ A.card * ((r - A.card : ℕ) : R)) •
      match shiftSubset S A with
      | some S' => wedgeMonoBasis (r - 1 - A.card) S'
      | none => 0

def TtildeR {R : Type*} [CommRing R] (r : ℕ) : ExtPolyR R r →ₗ[R] ExtPolyR R (r + 1) :=
  Finsupp.lsum R fun S => LinearMap.smulRight LinearMap.id (TtildeBasis r S)

/-- Complex exterior operator `T̃_r : ⋀^r ℂ[t] → ⋀^{r+1} ℂ[t]`. -/
abbrev Ttilde (r : ℕ) : ExtPoly r →ₗ[ℂ] ExtPoly (r + 1) :=
  TtildeR (R := ℂ) r

/-- Companion shifted operator `T̃_r^{[1]} : ⋀^r R[t] → ⋀^{r+1} R[t]` (`[u^r]` coefficient). -/
def Ttilde1Basis {R : Type*} [CommRing R] (r : ℕ) (S : SubNat r) : ExtPolyR R (r + 1) :=
  ∑ A ∈ S.1.powerset,
    ((-1 : R) ^ A.card * ((r + 1 - A.card : ℕ) : R)) •
      match shiftSubset S A with
      | some S' => wedgeMonoBasis (r - A.card) S'
      | none => 0

def Ttilde1R {R : Type*} [CommRing R] (r : ℕ) : ExtPolyR R r →ₗ[R] ExtPolyR R (r + 1) :=
  Finsupp.lsum R fun S => LinearMap.smulRight LinearMap.id (Ttilde1Basis r S)

/-- Complex companion operator `T̃_r^{[1]}`. -/
abbrev Ttilde1 (r : ℕ) : ExtPoly r →ₗ[ℂ] ExtPoly (r + 1) :=
  Ttilde1R (R := ℂ) r

lemma TtildeR_single {R : Type*} [CommRing R] (r : ℕ) (S : SubNat r) (c : R) :
    TtildeR r (Finsupp.single S c) = c • TtildeBasis r S := by
  simp [TtildeR]

lemma Ttilde1R_single {R : Type*} [CommRing R] (r : ℕ) (S : SubNat r) (c : R) :
    Ttilde1R r (Finsupp.single S c) = c • Ttilde1Basis r S := by
  simp [Ttilde1R]

/-- Ring-homomorphism naturality of `TtildeR`: integer/rational kernel vectors lift directly to `ℂ`. -/
lemma TtildeR_mapRange {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (φ : R₁ →+* R₂)
    (r : ℕ) (ω : ExtPolyR R₁ r) :
    Finsupp.mapRange φ (map_zero φ) (TtildeR r ω) =
      TtildeR r (Finsupp.mapRange φ (map_zero φ) ω) := by
  have hwedge : ∀ (m : ℕ) (S : SubNat r),
      Finsupp.mapRange φ (map_zero φ) (wedgeMonoBasis (R := R₁) m S) = wedgeMonoBasis (R := R₂) m S := by
    intro m S
    by_cases h : m ∉ S.1
    · simp only [wedgeMonoBasis, dif_pos h]
      ext T
      simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      split_ifs <;> simp [map_mul, map_pow]
    · simp [wedgeMonoBasis, dif_neg h]
  induction ω using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.mapRange_add (map_add φ), hx, hy, Finsupp.mapRange_add (map_add φ), map_add]
  | single S c =>
    rw [TtildeR_single, Finsupp.mapRange_single, TtildeR_single]
    have hsm : ∀ (a : R₁) (v : ExtPolyR R₁ (r + 1)),
        Finsupp.mapRange φ (map_zero φ) (a • v) = φ a • Finsupp.mapRange φ (map_zero φ) v := by
      intro a v; ext T; simp [Finsupp.mapRange_apply, map_mul]
    rw [hsm]; congr 1
    by_cases hr : r = 0
    · simp [TtildeBasis, hr]
    · simp only [TtildeBasis, hr, ↓reduceIte]
      have hsum : ∀ (s : Finset (Finset ℕ)) (g : Finset ℕ → ExtPolyR R₁ (r + 1)),
          Finsupp.mapRange φ (map_zero φ) (∑ i ∈ s, g i) = ∑ i ∈ s, Finsupp.mapRange φ (map_zero φ) (g i) := by
        intro s g; ext T; simp [Finsupp.mapRange_apply, map_sum]
      rw [hsum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [hsm, map_mul, map_pow, map_neg, map_one, map_natCast]
      congr 1
      cases shiftSubset S A with
      | none => simp
      | some S' => exact hwedge _ S'

/-- Express `TtildeBasis r S` via `evalWedgeR` by summing over `B ⊆ Fin r` (`|B| < r`). -/
lemma TtildeBasis_eq_evalWedge {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (S : SubNat r) :
    TtildeBasis (R := R) r S =
      ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r),
        ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) •
          wedgeMonoR (r - 1 - B.card)
            (evalWedgeR (fun j : Fin r =>
              Polynomial.X ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0))) := by
  have hr0 : r ≠ 0 := by omega
  simp only [TtildeBasis, hr0, ↓reduceIte]
  let emb := S.1.orderEmbOfFin S.2
  refine Finset.sum_bij (fun A _ => Finset.univ.filter fun j : Fin r => emb j ∈ A) ?_ ?_ ?_ ?_
  · intro A hA
    have ⟨hAS, hcardA⟩ := Finset.mem_filter.mp hA
    have hAS' : A ⊆ S.1 := Finset.mem_powerset.mp hAS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    have himg : (Finset.univ.filter fun j : Fin r => emb j ∈ A).image emb = A := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hxA
        have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hAS' hxA
        obtain ⟨j, rfl⟩ := hmem
        exact ⟨j, hxA, rfl⟩
    rw [← Finset.card_image_of_injective _ emb.injective, himg]; exact hcardA
  · intro A₁ hA₁ A₂ hA₂ hEq
    have hS1 : A₁ ⊆ S.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₁).1
    have hS2 : A₂ ⊆ S.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₂).1
    ext x
    by_cases hxS : x ∈ S.1
    · have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hxS
      obtain ⟨j, rfl⟩ := hmem
      have := Finset.ext_iff.mp hEq j
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
    · exact ⟨fun h => absurd (hS1 h) hxS, fun h => absurd (hS2 h) hxS⟩
  · intro B hB
    have hcardB : B.card < r := (Finset.mem_filter.mp hB).2
    refine ⟨B.image emb, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
    · intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.orderEmbOfFin_mem S.1 S.2 j
    · rw [Finset.card_image_of_injective _ emb.injective]; exact hcardB
    · ext j; simp [emb.injective.eq_iff]
  · intro A hA
    have hAS : A ⊆ S.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    let B := Finset.univ.filter fun j : Fin r => emb j ∈ A
    have hBcard : B.card = A.card := by
      have himg : B.image emb = A := by
        ext x; simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hxA
          have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hAS hxA
          obtain ⟨j, rfl⟩ := hmem; exact ⟨j, hxA, rfl⟩
      rw [← Finset.card_image_of_injective _ emb.injective, himg]
    rw [hBcard]
    congr 1
    let g : Fin r → ℕ := fun j => emb j + if emb j ∈ A then 1 else 0
    have hg_mono : Monotone g := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_refl _
      · have hlt' : emb i < emb j := emb.strictMono hlt
        dsimp only [g]; split_ifs <;> omega
    have hS'_eq : S.1.image (fun x => if x ∈ A then x + 1 else x) = Finset.univ.image g := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, g]
      constructor
      · rintro ⟨x, hxS, rfl⟩
        have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hxS
        obtain ⟨j, rfl⟩ := hmem
        exact ⟨j, by split_ifs <;> rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨emb j, Finset.orderEmbOfFin_mem S.1 S.2 j, by split_ifs <;> rfl⟩
    have hg_eval : (fun j : Fin r => Polynomial.X ^ (emb j + if j ∈ B then 1 else 0)) =
        (fun j : Fin r => (Polynomial.X : R[X]) ^ g j) := by
      funext j; simp [B, g]
    rw [hg_eval]
    unfold shiftSubset
    rw [hS'_eq]
    by_cases hcard : (Finset.univ.image g).card = r
    · rw [dif_pos hcard]
      -- `g` is injective + monotone, hence strictly monotone, so `evalWedgeR (X^g) = single ⟨image g, hcard⟩ 1`!
      have hg_inj : Function.Injective g := by
        rw [← Set.injOn_univ]
        have hce : (Finset.univ.image g).card = (Finset.univ : Finset (Fin r)).card := by
          rw [hcard, Finset.card_univ, Fintype.card_fin]
        simpa only [Finset.coe_univ] using Finset.injOn_of_card_image_eq hce
      have hg_sm : StrictMono g := hg_mono.strictMono_of_injective hg_inj
      let S' : SubNat r := ⟨Finset.univ.image g, hcard⟩
      have hord : ∀ j : Fin r, S'.1.orderEmbOfFin S'.2 j = g j := fun j =>
        (congrFun (Finset.orderEmbOfFin_unique S'.2 (fun t => Finset.mem_image_of_mem g (Finset.mem_univ t)) hg_sm) j).symm
      have hew : evalWedgeR (R := R) (fun j : Fin r => Polynomial.X ^ g j) = Finsupp.single S' 1 := by
        simpa only [hord] using evalWedgeR_X_pow (R := R) S'
      rw [hew, wedgeMonoR_single, one_smul]
    · rw [dif_neg hcard]
      have hg_not_inj : ¬ Function.Injective g := by
        intro hinj
        exact hcard (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
      have hex_adj : ∃ (i j : Fin r), i < j ∧ g i = g j := by
        obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hg_not_inj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨u, v, hlt, huv⟩
        · exact ⟨v, u, hgt, huv.symm⟩
      obtain ⟨i, j, hij, hgij⟩ := hex_adj
      rw [evalWedgeR_eq_zero_of_eq _ hij (by rw [hgij]), map_zero]

/-! ## Section 2: Quotient `A_Ω = ℂ[t]/(Ω(t))` and Universal Intertwining (Theorem 3.12(1a)) -/

/-- Matrix entry of `⋀^r π_Ω : ⋀^r ℂ[t] → (SubFin q r → ℂ)` on basis `S : SubNat r`. -/
def extProjBasis (Ω : ℂ[X]) (q r : ℕ) (S : SubNat r) : SubFin q r → ℂ :=
  fun K =>
    (Matrix.of fun i j : Fin r =>
      ((Polynomial.X ^ (S.1.orderEmbOfFin S.2 j)) %ₘ Ω).coeff (K.1.orderEmbOfFin K.2 i).1).det

/-- Quotient map `⋀^r π_Ω : ⋀^r ℂ[t] → ⋀^r (ℂ[t]/(Ω(t)))`. -/
def extProj (Ω : ℂ[X]) (q r : ℕ) : ExtPoly r →ₗ[ℂ] (SubFin q r → ℂ) :=
  Finsupp.lsum ℂ fun S => LinearMap.smulRight LinearMap.id (extProjBasis Ω q r S)

/-- Embed a `SubFin q r` subset into `SubNat r` via `Fin.valEmbedding`. -/
def subFinToSubNat {q r : ℕ} (K : SubFin q r) : SubNat r :=
  ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩

/-- Canonical section `⋀^r (ℂ[t]/(Ω(t))) → ⋀^r ℂ[t]` lifting degrees `< q`. -/
def extLift (q r : ℕ) : (SubFin q r → ℂ) →ₗ[ℂ] ExtPoly r where
  toFun v := ∑ K : SubFin q r, v K • Finsupp.single (subFinToSubNat K) 1
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- Induced operator `T̃_{r, Ω} : ⋀^r A_Ω → ⋀^{r+1} A_Ω`. -/
def TtildeMod (Ω : ℂ[X]) (q r : ℕ) : (SubFin q r → ℂ) →ₗ[ℂ] (SubFin q (r + 1) → ℂ) :=
  (extProj Ω q (r + 1)).comp ((Ttilde r).comp (extLift q r))

/-- Determinant formula for `extProj Ω q r (evalWedgeR v)`. -/
lemma extProj_evalWedge (Ω : ℂ[X]) (q r : ℕ) (v : Fin r → ℂ[X]) (K : SubFin q r) :
    extProj Ω q r (evalWedgeR v) K =
      (Matrix.of fun i j : Fin r => ((v j) %ₘ Ω).coeff (K.1.orderEmbOfFin K.2 i).1).det := by
  -- Multilinearity in `v` reduces to `v j = X^(m j)`; then skew-symmetry reduces to strictly increasing `m`!
  have hmult : ∀ {d : ℕ} (w : Fin d → ℂ[X]) (K' : SubFin q d),
      extProj Ω q d (evalWedgeR w) K' =
        (Matrix.of fun i j : Fin d => ((w j) %ₘ Ω).coeff (K'.1.orderEmbOfFin K'.2 i).1).det := by
    intro d
    induction d with
    | zero =>
      intro w K'
      have hK : K' = ⟨∅, rfl⟩ := Subtype.ext (Finset.card_eq_zero.mp K'.2)
      simp [evalWedgeR, extProj, extProjBasis, Matrix.det_isEmpty]
    | succ d ih =>
      intro w K'
      -- Expand `w 0` as a finite sum of monomials `c * X^m` and expand the `(d+1) × (d+1)` det along column `0`!
      have hmono : ∀ (m : ℕ) (u : Fin d → ℂ[X]),
          extProj Ω q (d + 1) (wedgeMono m (evalWedgeR u)) K' =
            (Matrix.of fun i j : Fin (d + 1) =>
              ((Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ m) u j) %ₘ Ω).coeff (K'.1.orderEmbOfFin K'.2 i).1).det := by
        intro m u
        -- Expand `evalWedgeR u` in its `SubNat d` basis!
        have hbasis : ∀ S : SubNat d,
            extProj Ω q (d + 1) (wedgeMonoBasis m S) K' =
              (Matrix.of fun i j : Fin (d + 1) =>
                ((Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ m) (fun t => Polynomial.X ^ (S.1.orderEmbOfFin S.2 t)) j) %ₘ Ω).coeff
                  (K'.1.orderEmbOfFin K'.2 i).1).det := by
          intro S
          unfold wedgeMonoBasis
          by_cases hm : m ∉ S.1
          · rw [dif_pos hm, map_smul, Pi.smul_apply, smul_eq_mul]
            simp only [extProj, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
            simp only [extProjBasis]
            let T : SubNat (d + 1) := ⟨insert m S.1, by rw [Finset.card_insert_of_notMem hm, S.2]⟩
            have hmem : m ∈ Set.range (T.1.orderEmbOfFin T.2) := by
              rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self m S.1
            obtain ⟨r₀, hr₀⟩ := hmem
            have hr0_val : r₀.1 = (S.1.filter (· < m)).card := by
              have himg : S.1.filter (· < m) = (Finset.univ.filter fun s : Fin (d + 1) => s < r₀).image (T.1.orderEmbOfFin T.2) := by
                ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hxS, hlt⟩
                  have hxm : x ∈ Set.range (T.1.orderEmbOfFin T.2) := by
                    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem hxS
                  obtain ⟨s, rfl⟩ := hxm
                  exact ⟨s, (T.1.orderEmbOfFin T.2).lt_iff_lt.mp (hr₀.symm ▸ hlt), rfl⟩
                · rintro ⟨s, hs, rfl⟩
                  have hlt := (T.1.orderEmbOfFin T.2).lt_iff_lt.mpr hs
                  rw [hr₀] at hlt
                  have hxT := Finset.orderEmbOfFin_mem T.1 T.2 s
                  exact ⟨(Finset.mem_insert.mp hxT).resolve_left (ne_of_lt hlt), hlt⟩
              rw [himg, Finset.card_image_of_injective _ (T.1.orderEmbOfFin T.2).injective]
              have hfin : (Finset.univ.filter fun s : Fin (d + 1) => s < r₀) = (Finset.range r₀.1).attach.image
                  (fun t => ⟨t.1, lt_trans (Finset.mem_range.mp t.2) r₀.2⟩) := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, Subtype.exists, Finset.mem_range]
                exact ⟨fun hs => ⟨s.1, hs, Fin.ext rfl⟩, fun ⟨t, ht, hst⟩ => hst ▸ ht⟩
              rw [hfin, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
                Finset.card_attach, Finset.card_range]
            have hrel : ∀ s : Fin d, T.1.orderEmbOfFin T.2 (r₀.succAbove s) = S.1.orderEmbOfFin S.2 s := by
              have hsm : StrictMono (fun s : Fin d => T.1.orderEmbOfFin T.2 (r₀.succAbove s)) :=
                (T.1.orderEmbOfFin T.2).strictMono.comp (Fin.strictMono_succAbove r₀)
              have hmemS : ∀ s : Fin d, T.1.orderEmbOfFin T.2 (r₀.succAbove s) ∈ S.1 := fun s =>
                (Finset.mem_insert.mp (Finset.orderEmbOfFin_mem T.1 T.2 _)).resolve_left
                  (fun h => Fin.succAbove_ne r₀ s ((T.1.orderEmbOfFin T.2).injective (h.trans hr₀.symm)))
              intro s; exact congrFun (Finset.orderEmbOfFin_unique S.2 hmemS hsm) s
            let σ : Equiv.Perm (Fin (d + 1)) :=
              Equiv.ofBijective (Fin.cons r₀ r₀.succAbove) (Finite.injective_iff_bijective.mp fun a b h => by
                cases a using Fin.cases with
                | zero => cases b using Fin.cases with
                  | zero => rfl
                  | succ t => simp only [Fin.cons_zero, Fin.cons_succ] at h; exact absurd h.symm (Fin.succAbove_ne r₀ t)
                | succ s => cases b using Fin.cases with
                  | zero => simp only [Fin.cons_zero, Fin.cons_succ] at h; exact absurd h (Fin.succAbove_ne r₀ s)
                  | succ t => simp only [Fin.cons_succ] at h; exact congrArg Fin.succ (Fin.succAbove_right_injective h))
            have hsub : (Matrix.of fun i j : Fin (d + 1) =>
                  ((Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ m) (fun t => Polynomial.X ^ (S.1.orderEmbOfFin S.2 t)) j) %ₘ Ω).coeff
                    (K'.1.orderEmbOfFin K'.2 i).1) =
                (Matrix.of fun i j : Fin (d + 1) =>
                  ((Polynomial.X ^ (T.1.orderEmbOfFin T.2 j)) %ₘ Ω).coeff (K'.1.orderEmbOfFin K'.2 i).1).submatrix id σ := by
              ext i j
              cases j using Fin.cases with
              | zero => simp [σ, hr₀]
              | succ s => simp [σ, hrel s]
            rw [hsub, Matrix.det_permute', ← hr0_val]
            have hsig : (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ r₀.1 := by
              have hfact : ∀ (k : ℕ) (hk : k < d + 1) (ρ : Equiv.Perm (Fin (d + 1))),
                  (∀ x, ρ x = Fin.cons (α := fun _ => Fin (d + 1)) ⟨k, hk⟩ (Fin.succAbove ⟨k, hk⟩) x) →
                  (Equiv.Perm.sign ρ : ℤ) = (-1 : ℤ) ^ k := by
                intro k
                induction k with
                | zero =>
                  intro hk ρ hρ
                  have h1 : ρ = 1 := Equiv.ext fun x => by
                    rw [hρ x]; cases x using Fin.cases with
                    | zero => simp
                    | succ s => simp [Fin.succAbove]
                  simp [h1]
                | succ k ihk =>
                  intro hk ρ hρ
                  let a' : Fin (d + 1) := ⟨k, by omega⟩
                  let b' : Fin (d + 1) := ⟨k + 1, hk⟩
                  have hab : a' ≠ b' := fun h => by have := congrArg Fin.val h; simp [a', b'] at this
                  let ρ' : Equiv.Perm (Fin (d + 1)) := Equiv.swap a' b' * ρ
                  have hρ'_eq : ∀ x, ρ' x = Fin.cons (α := fun _ => Fin (d + 1)) a' a'.succAbove x := by
                    intro x; change Equiv.swap a' b' (ρ x) = _; rw [hρ x]
                    cases x using Fin.cases with
                    | zero => simp [a', b']
                    | succ s =>
                      simp only [Fin.cons_succ, Fin.succAbove]
                      by_cases hsk : s.1 < k
                      · rw [if_pos (show s.castSucc < b' from by simp [Fin.lt_def, b']; omega),
                            if_pos (show s.castSucc < a' from by simp [Fin.lt_def, a']; omega)]
                        exact Equiv.swap_apply_of_ne_of_ne
                          (fun h => by have := congrArg Fin.val h; simp [a'] at this; omega)
                          (fun h => by have := congrArg Fin.val h; simp [b'] at this; omega)
                      · by_cases hse : s.1 = k
                        · rw [if_pos (show s.castSucc < b' from by simp [Fin.lt_def, b']; omega),
                              if_neg (show ¬ s.castSucc < a' from by simp [Fin.lt_def, a']; omega)]
                          have : s.castSucc = a' := Fin.ext hse
                          rw [this, Equiv.swap_apply_left]; exact Fin.ext (by simp [b', hse])
                        · rw [if_neg (show ¬ s.castSucc < b' from by simp [Fin.lt_def, b']; omega),
                              if_neg (show ¬ s.castSucc < a' from by simp [Fin.lt_def, a']; omega)]
                          exact Equiv.swap_apply_of_ne_of_ne
                            (fun h => by have := congrArg Fin.val h; simp [a'] at this; omega)
                            (fun h => by have := congrArg Fin.val h; simp [b'] at this; omega)
                  have hhmul : ρ = Equiv.swap a' b' * ρ' := by simp [ρ', ← mul_assoc]
                  rw [hhmul, map_mul, Equiv.Perm.sign_swap hab, Units.val_mul, Units.val_neg, Units.val_one,
                      ihk (by omega) ρ' hρ'_eq, pow_succ]
                  ring
              exact hfact r₀.1 r₀.2 σ fun _ => rfl
            rw [hsig]; push_cast; rfl
          · rw [dif_neg hm, map_zero, Pi.zero_apply]
            have hmS : m ∈ S.1 := Classical.not_not.mp hm
            have hmem : m ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hmS
            obtain ⟨t, ht⟩ := hmem
            symm
            exact Matrix.det_zero_of_column_eq (Fin.succ_ne_zero t).symm fun i => by simp [ht]
        -- Expand BOTH sides along column `0` (LHS via `Finsupp.induction` on `evalWedgeR u`, RHS via `det_succ_column_zero`)!
        have hcol0 : ∀ ω : ExtPoly d,
            extProj Ω q (d + 1) (wedgeMono m ω) K' =
              ∑ i : Fin (d + 1), (-1 : ℂ) ^ i.1 *
                ((Polynomial.X ^ m %ₘ Ω).coeff (K'.1.orderEmbOfFin K'.2 i).1) *
                extProj Ω q d ω ⟨K'.1.erase (K'.1.orderEmbOfFin K'.2 i),
                  by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem K'.1 K'.2 i), K'.2]; omega⟩ := by
          intro ω
          induction ω using Finsupp.induction_linear with
          | zero => simp
          | add x y hx hy =>
            simp only [map_add, Pi.add_apply, hx, hy, mul_add, Finset.sum_add_distrib]
          | single S c =>
            rw [wedgeMonoR_single, map_smul, Pi.smul_apply, smul_eq_mul, hbasis S,
                Matrix.det_succ_column_zero]
            simp only [extProj, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
              Pi.smul_apply, smul_eq_mul, extProjBasis, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hsubK : ∀ t : Fin d, K'.1.orderEmbOfFin K'.2 (i.succAbove t) =
                (K'.1.erase (K'.1.orderEmbOfFin K'.2 i)).orderEmbOfFin
                  (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem K'.1 K'.2 i), K'.2]; omega) t := by
              have hsm : StrictMono (fun t : Fin d => K'.1.orderEmbOfFin K'.2 (i.succAbove t)) :=
                (K'.1.orderEmbOfFin K'.2).strictMono.comp (Fin.strictMono_succAbove i)
              have hmemE : ∀ t : Fin d, K'.1.orderEmbOfFin K'.2 (i.succAbove t) ∈ K'.1.erase (K'.1.orderEmbOfFin K'.2 i) := fun t =>
                Finset.mem_erase.mpr ⟨(K'.1.orderEmbOfFin K'.2).injective.ne (Fin.succAbove_ne i t),
                  Finset.orderEmbOfFin_mem K'.1 K'.2 _⟩
              intro t; exact congrFun (Finset.orderEmbOfFin_unique _ hmemE hsm) t
            have hmat_eq : (Matrix.of fun r s : Fin (d + 1) =>
                  ((Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ m) (fun t => Polynomial.X ^ (S.1.orderEmbOfFin S.2 t)) s) %ₘ Ω).coeff
                    (K'.1.orderEmbOfFin K'.2 r).1).submatrix i.succAbove Fin.succ =
                Matrix.of fun r s : Fin d =>
                  ((Polynomial.X ^ (S.1.orderEmbOfFin S.2 s)) %ₘ Ω).coeff
                    ((K'.1.erase (K'.1.orderEmbOfFin K'.2 i)).orderEmbOfFin
                      (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem K'.1 K'.2 i), K'.2]; omega) r).1 := by
              ext r s; simp [hsubK r]
            rw [hmat_eq]; simp; ring
        rw [hcol0 (evalWedgeR u), Matrix.det_succ_column_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ih u ⟨K'.1.erase (K'.1.orderEmbOfFin K'.2 i),
          by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem K'.1 K'.2 i), K'.2]; omega⟩]
        have hsubK : ∀ t : Fin d, K'.1.orderEmbOfFin K'.2 (i.succAbove t) =
            (K'.1.erase (K'.1.orderEmbOfFin K'.2 i)).orderEmbOfFin
              (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem K'.1 K'.2 i), K'.2]; omega) t := by
          have hsm : StrictMono (fun t : Fin d => K'.1.orderEmbOfFin K'.2 (i.succAbove t)) :=
            (K'.1.orderEmbOfFin K'.2).strictMono.comp (Fin.strictMono_succAbove i)
          have hmemE : ∀ t : Fin d, K'.1.orderEmbOfFin K'.2 (i.succAbove t) ∈ K'.1.erase (K'.1.orderEmbOfFin K'.2 i) := fun t =>
            Finset.mem_erase.mpr ⟨(K'.1.orderEmbOfFin K'.2).injective.ne (Fin.succAbove_ne i t),
              Finset.orderEmbOfFin_mem K'.1 K'.2 _⟩
          intro t; exact congrFun (Finset.orderEmbOfFin_unique _ hmemE hsm) t
        have hmat_eq : (Matrix.of fun r s : Fin (d + 1) =>
              ((Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ m) u s) %ₘ Ω).coeff (K'.1.orderEmbOfFin K'.2 r).1).submatrix i.succAbove Fin.succ =
            Matrix.of fun r s : Fin d => ((u s) %ₘ Ω).coeff
              ((K'.1.erase (K'.1.orderEmbOfFin K'.2 i)).orderEmbOfFin
                (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem K'.1 K'.2 i), K'.2]; omega) r).1 := by
          ext r s; simp [hsubK r]
        rw [hmat_eq]; simp
      -- Now expand `w 0` over `w 0`'s monomials using `Polynomial.as_sum_support_C_mul_X_pow`!
      have hcons : w = Fin.cons (α := fun _ => ℂ[X]) (w 0) (fun t => w t.succ) := by
        funext j; cases j using Fin.cases <;> rfl
      change extProj Ω q (d + 1) (wedgePolyR (w 0) (evalWedgeR (fun t => w t.succ))) K' = _
      conv_rhs => rw [hcons]
      rw [wedgePolyR, LinearMap.coe_sum, Finset.sum_apply, map_sum, Finset.sum_apply]
      simp_rw [LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul, hmono, Matrix.det_succ_column_zero, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlin : ((w 0) %ₘ Ω).coeff (K'.1.orderEmbOfFin K'.2 i).1 =
          ∑ m ∈ (w 0).support, (w 0).coeff m * ((Polynomial.X ^ m) %ₘ Ω).coeff (K'.1.orderEmbOfFin K'.2 i).1 := by
        have hsum_mod : ∀ (s : Finset ℕ) (f : ℕ → ℂ[X]), (∑ m ∈ s, f m) %ₘ Ω = ∑ m ∈ s, (f m %ₘ Ω) := by
          intro s f; classical induction s using Finset.induction_on with
          | empty => simp [Polynomial.zero_modByMonic]
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]
        conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow (w 0)]
        rw [hsum_mod, Polynomial.finset_sum_coeff]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic, Polynomial.coeff_smul, smul_eq_mul]
      simp only [Matrix.of_apply, Fin.cons_zero]
      rw [hlin, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsub_eq : (Matrix.of fun r s : Fin (d + 1) =>
            ((Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ m) (fun t => w t.succ) s) %ₘ Ω).coeff (K'.1.orderEmbOfFin K'.2 r).1).submatrix i.succAbove Fin.succ =
          (Matrix.of fun r s : Fin (d + 1) =>
            ((Fin.cons (α := fun _ => ℂ[X]) (w 0) (fun t => w t.succ) s) %ₘ Ω).coeff (K'.1.orderEmbOfFin K'.2 r).1).submatrix i.succAbove Fin.succ := by
        ext r s; simp
      rw [hsub_eq]; ring
  exact hmult v K

lemma extProj_comp_extLift {Ω : ℂ[X]} (hΩm : Ω.Monic) (hΩd : Ω.natDegree = q) (r : ℕ)
    (v : SubFin q r → ℂ) :
    extProj Ω q r (extLift q r v) = v := by
  ext K
  simp only [extLift, subFinToSubNat, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, extProj, Finsupp.lsum_single, LinearMap.smulRight_apply,
    LinearMap.id_apply, one_smul, extProjBasis]
  have hterm : ∀ L : SubFin q r,
      (Matrix.of fun i j : Fin r =>
        ((Polynomial.X ^ ((L.1.map Fin.valEmbedding).orderEmbOfFin (by rw [Finset.card_map, L.2]) j)) %ₘ Ω).coeff
          (K.1.orderEmbOfFin K.2 i).1).det = if L = K then 1 else 0 := by
    intro L
    have hord : ∀ j : Fin r, (L.1.map Fin.valEmbedding).orderEmbOfFin (by rw [Finset.card_map, L.2]) j =
        (L.1.orderEmbOfFin L.2 j).1 := by
      have hsm : StrictMono (fun j : Fin r => (L.1.orderEmbOfFin L.2 j).1) := (L.1.orderEmbOfFin L.2).strictMono
      have hmem : ∀ j : Fin r, (L.1.orderEmbOfFin L.2 j).1 ∈ L.1.map Fin.valEmbedding := fun j =>
        Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem L.1 L.2 j)
      intro j; exact (congrFun (Finset.orderEmbOfFin_unique _ hmem hsm) j).symm
    have hmod : ∀ j : Fin r, (Polynomial.X ^ (L.1.orderEmbOfFin L.2 j).1 : ℂ[X]) %ₘ Ω =
        Polynomial.X ^ (L.1.orderEmbOfFin L.2 j).1 := fun j =>
      Polynomial.modByMonic_eq_self_iff hΩm |>.mpr (by
        rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hΩm.ne_zero, hΩd]
        exact_mod_cast (L.1.orderEmbOfFin L.2 j).2)
    have hM : (Matrix.of fun i j : Fin r =>
          ((Polynomial.X ^ ((L.1.map Fin.valEmbedding).orderEmbOfFin (by rw [Finset.card_map, L.2]) j)) %ₘ Ω).coeff
            (K.1.orderEmbOfFin K.2 i).1) =
        Matrix.of fun i j : Fin r => if K.1.orderEmbOfFin K.2 i = L.1.orderEmbOfFin L.2 j then (1 : ℂ) else 0 := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, hord j, hmod j, Polynomial.coeff_X_pow]
      simp [Fin.ext_iff]
    rw [hM]
    by_cases hLK : L = K
    · subst hLK
      rw [if_pos rfl]
      have h1 : (Matrix.of fun i j : Fin r => if L.1.orderEmbOfFin L.2 i = L.1.orderEmbOfFin L.2 j then (1 : ℂ) else 0) = 1 := by
        ext i j; simp [Matrix.one_apply, (L.1.orderEmbOfFin L.2).injective.eq_iff]
      rw [h1, Matrix.det_one]
    · rw [if_neg hLK]
      have hne : L.1 ≠ K.1 := fun h => hLK (Subtype.ext h)
      have hex : ∃ x ∈ L.1, x ∉ K.1 := by
        by_contra hall; push_neg at hall
        exact hne (Finset.eq_of_subset_of_card_le hall (by rw [L.2, K.2]))
      obtain ⟨x, hxL, hxK⟩ := hex
      have hmem : x ∈ Set.range (L.1.orderEmbOfFin L.2) := by rw [Finset.range_orderEmbOfFin]; exact hxL
      obtain ⟨j, rfl⟩ := hmem
      refine Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_
      simp only [Matrix.of_apply]
      exact if_neg fun h => hxK (by rw [← h]; exact Finset.orderEmbOfFin_mem K.1 K.2 i)
  simp_rw [hterm]
  rw [Finset.sum_eq_single K]
  · simp
  · intro L _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ K) h

/-- **Theorem 3.12(1a) (Universal intertwining `(⋀^{r+1} π_Ω) ∘ T̃_r = T̃_{r, Ω} ∘ (⋀^r π_Ω)`).** -/
theorem theorem_3_12_intertwining {Ω : ℂ[X]} (hΩm : Ω.Monic) {q r : ℕ} (hΩd : Ω.natDegree = q)
    (hr : 1 ≤ r) :
    (extProj Ω q (r + 1)).comp (Ttilde r) = (TtildeMod Ω q r).comp (extProj Ω q r) := by
  ext S K
  simp only [LinearMap.comp_apply, TtildeMod]
  -- Evaluate `extProj Ω q (r + 1) (Ttilde r (evalWedgeR v))` for ANY `v : Fin r → ℂ[X]`:
  -- show it depends ONLY on `v j %ₘ Ω`!
  have hTtilde_eval : ∀ (v : Fin r → ℂ[X]),
      Ttilde r (evalWedgeR v) =
        ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r),
          ((-1 : ℂ) ^ B.card * ((r - B.card : ℕ) : ℂ)) •
            wedgeMono (r - 1 - B.card)
              (evalWedgeR (fun j : Fin r => if j ∈ B then Polynomial.X * v j else v j)) := by
    -- Prove by multilinearity in `v`: both sides are multilinear in `v 0, ..., v (r-1)` and agree on monomials!
    intro v
    have haux : ∀ (m : ℕ) (hm : m ≤ r) (u : Fin r → ℂ[X]),
        (∀ j : Fin r, m ≤ j.1 → ∃ d : ℕ, u j = Polynomial.X ^ d) →
        Ttilde r (evalWedgeR u) =
          ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r),
            ((-1 : ℂ) ^ B.card * ((r - B.card : ℕ) : ℂ)) •
              wedgeMono (r - 1 - B.card)
                (evalWedgeR (fun j : Fin r => if j ∈ B then Polynomial.X * u j else u j)) := by
      intro m
      induction m with
      | zero =>
        intro _ u hu
        -- Every `u j = X ^ (d j)`.
        choose d hd using fun j : Fin r => hu j (Nat.zero_le _)
        have hu_eq : u = fun j => Polynomial.X ^ d j := funext hd
        rw [hu_eq]
        by_cases hinj : Function.Injective d
        · -- `d` is injective, so `d = S0.orderEmb ∘ σ` for a permutation `σ`!
          let S0 : SubNat r := ⟨Finset.univ.image d, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
          let emb := S0.1.orderEmbOfFin S0.2
          have hmem : ∀ j : Fin r, d j ∈ Set.range emb := fun j => by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem d (Finset.mem_univ j)
          let τfun : Fin r → Fin r := fun j => Classical.choose (hmem j)
          have hτspec : ∀ j, emb (τfun j) = d j := fun j => Classical.choose_spec (hmem j)
          have hτinj : Function.Injective τfun := fun a b h => hinj (by rw [← hτspec a, ← hτspec b, h])
          let τ : Equiv.Perm (Fin r) := Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτinj)
          have hd_eq : (fun j : Fin r => (Polynomial.X : ℂ[X]) ^ d j) =
              (fun j : Fin r => (Polynomial.X : ℂ[X]) ^ emb j) ∘ τ := by
            funext j; exact congrArg (Polynomial.X ^ ·) (hτspec j).symm
          rw [hd_eq, evalWedgeR_perm _ τ, map_smul, evalWedgeR_X_pow, TtildeR_single, one_smul,
              TtildeBasis_eq_evalWedge hr S0, Finset.smul_sum]
          refine Finset.sum_bij (fun B _ => B.image τ.symm) ?_ ?_ ?_ ?_
          · intro B hB
            have hlt : B.card < r := (Finset.mem_filter.mp hB).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
              by rw [Finset.card_image_of_injective _ τ.symm.injective]; exact hlt⟩
          · intro B₁ _ B₂ _ hEq
            ext j; have := Finset.ext_iff.mp hEq (τ.symm j)
            simpa [Finset.mem_image, τ.symm.injective.eq_iff] using this
          · intro B' hB'
            refine ⟨B'.image τ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
              by rw [Finset.card_image_of_injective _ τ.injective]; exact (Finset.mem_filter.mp hB').2⟩, ?_⟩
            ext j; simp [Finset.mem_image]
          · intro B _
            rw [Finset.card_image_of_injective _ τ.symm.injective]
            dsimp only [Function.comp_apply]
            have hcomp : (fun j : Fin r => if j ∈ B.image τ.symm then Polynomial.X * (Polynomial.X ^ emb (τ j))
                else Polynomial.X ^ emb (τ j)) =
                (fun j : Fin r => (Polynomial.X : ℂ[X]) ^ (emb j + if j ∈ B then 1 else 0)) ∘ τ := by
              funext j; dsimp only [Function.comp_apply]
              have hiff : j ∈ B.image τ.symm ↔ τ j ∈ B := by
                simp only [Finset.mem_image]
                exact ⟨fun ⟨a, ha, heq⟩ => by rw [← heq]; simpa using ha, fun h => ⟨τ j, h, by simp⟩⟩
              rw [if_congr hiff rfl rfl]
              split_ifs <;> simp [pow_succ, mul_comm]
            rw [hcomp, evalWedgeR_perm _ τ, map_smul, smul_comm]
        · -- `d` is NOT injective, so BOTH sides vanish!
          obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
          have hkill : ∀ (w : Fin r → ℂ[X]), w i = w j → evalWedgeR w = 0 := fun w hw => by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact evalWedgeR_eq_zero_of_eq w hlt hw
            · exact evalWedgeR_eq_zero_of_eq w hgt hw.symm
          rw [hkill _ (by rw [hij]), map_zero]
          symm
          let sw : Equiv.Perm (Fin r) := Equiv.swap i j
          set Sfilt := (Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r)
          set term : Finset (Fin r) → ExtPoly (r + 1) := fun C =>
            ((-1 : ℂ) ^ C.card * ((r - C.card : ℕ) : ℂ)) •
              wedgeMono (r - 1 - C.card)
                (evalWedgeR (fun t : Fin r => if t ∈ C then Polynomial.X * (Polynomial.X ^ d t) else Polynomial.X ^ d t))
          have hpair : ∀ B ∈ Sfilt, term B + term (B.image sw) = 0 := by
            intro B _
            by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B
            · have h0 : term B = 0 := by
                simp only [term]
                rw [hkill _ (by rw [if_pos hiB, if_pos hjB, hij]), map_zero, smul_zero]
              have h1 : term (B.image sw) = 0 := by
                have hi' : i ∈ B.image sw := Finset.mem_image.mpr ⟨j, hjB, by simp [sw]⟩
                have hj' : j ∈ B.image sw := Finset.mem_image.mpr ⟨i, hiB, by simp [sw]⟩
                simp only [term]
                rw [hkill _ (by rw [if_pos hi', if_pos hj', hij]), map_zero, smul_zero]
              rw [h0, h1, add_zero]
            · have hcard_eq : (B.image sw).card = B.card := Finset.card_image_of_injective _ sw.injective
              have hw_eq : (fun t : Fin r => if t ∈ B.image sw then (Polynomial.X : ℂ[X]) * (Polynomial.X ^ d t) else Polynomial.X ^ d t) =
                  (fun t : Fin r => if t ∈ B then (Polynomial.X : ℂ[X]) * (Polynomial.X ^ d t) else Polynomial.X ^ d t) ∘ sw := by
                funext t; dsimp only [Function.comp_apply]
                have hmem_iff : t ∈ B.image sw ↔ sw t ∈ B := by
                  simp only [Finset.mem_image]
                  exact ⟨fun ⟨a, ha, heq⟩ => by rw [← heq]; simp [sw, ha], fun h => ⟨sw t, h, by simp [sw]⟩⟩
                have hd_sw : d (sw t) = d t := by
                  by_cases hti : t = i
                  · subst hti; simp [sw, hij]
                  · by_cases htj : t = j
                    · subst htj; simp [sw, hij]
                    · simp [sw, Equiv.swap_apply_of_ne_of_ne hti htj]
                rw [if_congr hmem_iff rfl rfl, hd_sw]
              simp only [term, hcard_eq, hw_eq, sw, evalWedgeR_swap _ hne, map_neg, smul_neg, add_neg_cancel]
            · have hcard_eq : (B.image sw).card = B.card := Finset.card_image_of_injective _ sw.injective
              have hw_eq : (fun t : Fin r => if t ∈ B.image sw then (Polynomial.X : ℂ[X]) * (Polynomial.X ^ d t) else Polynomial.X ^ d t) =
                  (fun t : Fin r => if t ∈ B then (Polynomial.X : ℂ[X]) * (Polynomial.X ^ d t) else Polynomial.X ^ d t) ∘ sw := by
                funext t; dsimp only [Function.comp_apply]
                have hmem_iff : t ∈ B.image sw ↔ sw t ∈ B := by
                  simp only [Finset.mem_image]
                  exact ⟨fun ⟨a, ha, heq⟩ => by rw [← heq]; simp [sw, ha], fun h => ⟨sw t, h, by simp [sw]⟩⟩
                have hd_sw : d (sw t) = d t := by
                  by_cases hti : t = i
                  · subst hti; simp [sw, hij]
                  · by_cases htj : t = j
                    · subst htj; simp [sw, hij]
                    · simp [sw, Equiv.swap_apply_of_ne_of_ne hti htj]
                rw [if_congr hmem_iff rfl rfl, hd_sw]
              simp only [term, hcard_eq, hw_eq, sw, evalWedgeR_swap _ hne, map_neg, smul_neg, add_neg_cancel]
            · have h0 : term B = 0 := by
                simp only [term]
                rw [hkill _ (by rw [if_neg hiB, if_neg hjB, hij]), map_zero, smul_zero]
              have h1 : term (B.image sw) = 0 := by
                have hi' : i ∉ B.image sw := fun h => by
                  obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h
                  have : a = j := by rw [← sw.symm_apply_apply a, heq]; simp [sw]
                  exact hjB (this ▸ ha)
                have hj' : j ∉ B.image sw := fun h => by
                  obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h
                  have : a = i := by rw [← sw.symm_apply_apply a, heq]; simp [sw]
                  exact hiB (this ▸ ha)
                simp only [term]
                rw [hkill _ (by rw [if_neg hi', if_neg hj', hij]), map_zero, smul_zero]
              rw [h0, h1, add_zero]
          have h2sum : (∑ B ∈ Sfilt, term B) + (∑ B ∈ Sfilt, term B) = 0 := by
            have hbij : ∑ B ∈ Sfilt, term (B.image sw) = ∑ B ∈ Sfilt, term B := by
              refine Finset.sum_bij (fun B _ => B.image sw) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro B hB; exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
                  by rw [Finset.card_image_of_injective _ sw.injective]; exact (Finset.mem_filter.mp hB).2⟩
              · intro B₁ _ B₂ _ hEq
                ext t; have := Finset.ext_iff.mp hEq (sw t)
                simpa [Finset.mem_image, sw.injective.eq_iff] using this
              · intro B hB
                refine ⟨B.image sw, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
                  by rw [Finset.card_image_of_injective _ sw.injective]; exact (Finset.mem_filter.mp hB).2⟩, ?_⟩
                ext t; simp [Finset.mem_image, sw]
            conv_lhs => arg 2; rw [← hbij]
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_eq_zero fun B hB => hpair B hB
          have hsm2 : (2 : ℂ) • (∑ B ∈ Sfilt, term B) = 0 := by
            rw [two_smul]; exact h2sum
          exact (smul_eq_zero.mp hsm2).resolve_left (by norm_num)
      | succ m ih =>
        intro hm u hu
        let idx : Fin r := ⟨m, hm⟩
        have hupd : u = Function.update u idx (u idx) := (Function.update_eq_self idx u).symm
        rw [hupd]
        generalize u idx = f0
        induction f0 using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ =>
          rw [evalWedgeR_update_add, map_add, h₁, h₂, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [← smul_add, ← map_add]
          congr 2
          have hB : (fun j : Fin r => if j ∈ B then Polynomial.X * Function.update u idx (p₁ + p₂) j else Function.update u idx (p₁ + p₂) j) =
              Function.update (fun j : Fin r => if j ∈ B then Polynomial.X * u j else u j) idx
                ((if idx ∈ B then Polynomial.X * p₁ else p₁) + (if idx ∈ B then Polynomial.X * p₂ else p₂)) := by
            funext j
            by_cases hj : j = idx
            · subst hj; simp only [Function.update_self]; split_ifs <;> ring
            · simp only [Function.update_of_ne hj]
          have hB1 : (fun j : Fin r => if j ∈ B then Polynomial.X * Function.update u idx p₁ j else Function.update u idx p₁ j) =
              Function.update (fun j : Fin r => if j ∈ B then Polynomial.X * u j else u j) idx
                (if idx ∈ B then Polynomial.X * p₁ else p₁) := by
            funext j
            by_cases hj : j = idx
            · subst hj; simp only [Function.update_self]
            · simp only [Function.update_of_ne hj]
          have hB2 : (fun j : Fin r => if j ∈ B then Polynomial.X * Function.update u idx p₂ j else Function.update u idx p₂ j) =
              Function.update (fun j : Fin r => if j ∈ B then Polynomial.X * u j else u j) idx
                (if idx ∈ B then Polynomial.X * p₂ else p₂) := by
            funext j
            by_cases hj : j = idx
            · subst hj; simp only [Function.update_self]
            · simp only [Function.update_of_ne hj]
          rw [hB, hB1, hB2, evalWedgeR_update_add]
        | monomial d0 c =>
          rw [show Polynomial.monomial d0 c = c • (Polynomial.X ^ d0) by rw [Polynomial.X_pow_eq_monomial, Polynomial.smul_monomial, smul_eq_mul, mul_one]]
          rw [evalWedgeR_update_smul, map_smul, ih (by omega) (Function.update u idx (Polynomial.X ^ d0)) (fun j hj => by
            by_cases hji : j = idx
            · subst hji; exact ⟨d0, by simp⟩
            · rw [Function.update_of_ne hji]; exact hu j (by have : j.1 ≠ m := fun h => hji (Fin.ext h); omega))]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [smul_comm, ← map_smul]
          congr 2
          have hB : (fun j : Fin r => if j ∈ B then Polynomial.X * Function.update u idx (c • Polynomial.X ^ d0) j
              else Function.update u idx (c • Polynomial.X ^ d0) j) =
              Function.update (fun j : Fin r => if j ∈ B then Polynomial.X * u j else u j) idx
                (c • (if idx ∈ B then Polynomial.X * Polynomial.X ^ d0 else Polynomial.X ^ d0)) := by
            funext j; by_cases hj : j = idx
            · subst hj; simp only [Function.update_self]; split_ifs <;> simp [mul_smul_comm]
            · simp only [Function.update_of_ne hj]
          have hB0 : (fun j : Fin r => if j ∈ B then Polynomial.X * Function.update u idx (Polynomial.X ^ d0) j
              else Function.update u idx (Polynomial.X ^ d0) j) =
              Function.update (fun j : Fin r => if j ∈ B then Polynomial.X * u j else u j) idx
                (if idx ∈ B then Polynomial.X * Polynomial.X ^ d0 else Polynomial.X ^ d0) := by
            funext j
            by_cases hj : j = idx
            · subst hj; simp only [Function.update_self]
            · simp only [Function.update_of_ne hj]
          rw [hB, hB0, evalWedgeR_update_smul]
    exact haux r (le_refl r) v (fun j hj => absurd hj (not_le.mpr j.2))
  -- Now prove `extProj Ω q (r + 1) (Ttilde r (evalWedgeR v)) K` depends ONLY on `v j %ₘ Ω`!
  have hmod_inv : ∀ (v : Fin r → ℂ[X]),
      extProj Ω q (r + 1) (Ttilde r (evalWedgeR v)) K =
        extProj Ω q (r + 1) (Ttilde r (evalWedgeR (fun j => v j %ₘ Ω))) K := by
    intro v
    rw [hTtilde_eval v, hTtilde_eval (fun j => v j %ₘ Ω)]
    simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    congr 1
    have hw_eq : ∀ (u : Fin r → ℂ[X]),
        wedgeMono (r - 1 - B.card) (evalWedgeR u) = evalWedgeR (Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ (r - 1 - B.card)) u) := by
      intro u; simp [evalWedgeR, wedgePolyR_X_pow]
    rw [hw_eq, hw_eq, extProj_evalWedge, extProj_evalWedge]
    congr 1; ext i j
    cases j using Fin.cases with
    | zero => rfl
    | succ s =>
      simp only [Matrix.of_apply, Fin.cons_succ]
      split_ifs with hs
      · rw [modByMonic_mul_right hΩm]
      · rw [modByMonic_idem hΩm]
  -- Apply `hmod_inv` to `v j = X^(S.orderEmb j)`, and notice `evalWedgeR (fun j => v j %ₘ Ω) = extLift q r (extProj Ω q r (single S 1))`!
  have hS_eq : Finsupp.single S (1 : ℂ) = evalWedgeR (fun j : Fin r => Polynomial.X ^ (S.1.orderEmbOfFin S.2 j)) :=
    (evalWedgeR_X_pow S).symm
  have hlift_mod : ∀ (u : Fin r → ℂ[X]), (∀ j, (u j).degree < (q : WithBot ℕ)) →
      extLift q r (extProj Ω q r (evalWedgeR u)) = evalWedgeR u := by
    intro u hu
    have hmem_range : ∀ (w : Fin r → ℂ[X]), (∀ j, (w j).degree < (q : WithBot ℕ)) →
        ∃ c : SubFin q r → ℂ, evalWedgeR w = extLift q r c := by
      intro w hw
      have hsupp : ∀ {d : ℕ} (g : Fin d → ℂ[X]), (∀ j, (g j).degree < (q : WithBot ℕ)) →
          ∀ T ∈ (evalWedgeR g).support, ∀ x ∈ T.1, x < q := by
        intro d
        induction d with
        | zero =>
          intro g _ T hT x hx
          have hT0 : T = ⟨∅, rfl⟩ := by
            simp only [evalWedgeR, Finsupp.mem_support_iff, Finsupp.single_apply] at hT
            by_contra hne; exact hT (if_neg (Ne.symm hne))
          rw [hT0] at hx; exact absurd hx (Finset.notMem_empty x)
        | succ d ihd =>
          intro g hg T hT x hx
          change T ∈ (wedgePolyR (g 0) (evalWedgeR (fun t => g t.succ))).support at hT
          rw [wedgePolyR, LinearMap.coe_sum, Finset.sum_apply] at hT
          have hT' : (∑ m ∈ (g 0).support, ((g 0).coeff m • wedgeMono m) (evalWedgeR (fun t => g t.succ))) T ≠ 0 :=
            Finsupp.mem_support_iff.mp hT
          rw [Finsupp.finset_sum_apply] at hT'
          obtain ⟨m, hm, hTm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT'
          simp only [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul] at hTm
          have hne_w : wedgeMonoR (R := ℂ) m (evalWedgeR (fun t => g t.succ)) T ≠ 0 := right_ne_zero_of_mul hTm
          rw [wedgeMonoR, Finsupp.lsum_apply, Finsupp.sum] at hne_w
          obtain ⟨S', hS', hneS⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Finsupp.finset_sum_apply] using hne_w)
          simp only [LinearMap.smulRight_apply, LinearMap.id_apply, Finsupp.smul_apply, smul_eq_mul] at hneS
          have hwb : wedgeMonoBasis (R := ℂ) m S' T ≠ 0 := right_ne_zero_of_mul hneS
          unfold wedgeMonoBasis at hwb
          by_cases hnot : m ∉ S'.1
          · rw [dif_pos hnot, Finsupp.smul_single, Finsupp.single_apply] at hwb
            have hTeq : (⟨insert m S'.1, by rw [Finset.card_insert_of_notMem hnot, S'.2]⟩ : SubNat (d + 1)) = T := by
              by_contra hne; rw [if_neg hne] at hwb; exact hwb rfl
            rw [← hTeq] at hx
            rcases Finset.mem_insert.mp hx with hxm | hxS'
            · have hm_lt : (m : WithBot ℕ) < (q : WithBot ℕ) :=
                lt_of_le_of_lt (Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hm)) (hg 0)
              rw [hxm]; exact_mod_cast hm_lt
            · exact ihd (fun t => g t.succ) (fun t => hg t.succ) S' hS' x hxS'
          · rw [dif_neg hnot] at hwb; exact absurd rfl hwb
      refine ⟨fun L => evalWedgeR w (subFinToSubNat L), ?_⟩
      ext T
      simp only [extLift, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finset_sum_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases hT : ∀ x ∈ T.1, x < q
      · let L0 : SubFin q r :=
          ⟨T.1.attach.image fun x => ⟨x.1, hT x.1 x.2⟩, by
            rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
                Finset.card_attach, T.2]⟩
        have hL0 : subFinToSubNat L0 = T := by
          apply Subtype.ext; ext x; simp only [subFinToSubNat, L0, Finset.mem_map, Finset.mem_image, Finset.mem_attach,
            Subtype.exists, Fin.valEmbedding_apply, true_and]
          constructor
          · rintro ⟨a, ⟨y, hy, hya⟩, hax⟩
            have hyx : y = x := by rw [← hax, ← hya]
            exact hyx ▸ hy
          · intro hx; exact ⟨⟨x, hT x hx⟩, ⟨x, hx, rfl⟩, rfl⟩
        rw [Finset.sum_eq_single L0]
        · rw [if_pos hL0, hL0, mul_one]
        · intro L _ hne
          have hne' : subFinToSubNat L ≠ T := by
            intro heq; apply hne; apply Subtype.ext; ext a
            have h1 := Finset.ext_iff.mp (congrArg Subtype.val (heq.trans hL0.symm)) a.1
            simpa [subFinToSubNat, Finset.mem_map, Fin.val_inj] using h1
          rw [if_neg hne', mul_zero]
        · intro h; exact absurd (Finset.mem_univ L0) h
      · have h0 : evalWedgeR w T = 0 := by
          by_contra hne; exact hT (hsupp w hw T (Finsupp.mem_support_iff.mpr hne))
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun L _ => ?_
        have hne' : subFinToSubNat L ≠ T := by
          intro heq; apply hT; intro x hx; rw [← heq] at hx
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact a.2
        rw [if_neg hne', mul_zero]
    obtain ⟨c, hc⟩ := hmem_range u hu
    rw [hc, extProj_comp_extLift hΩm hΩd]
  have hdeg_mod : ∀ j : Fin r, ((Polynomial.X ^ (S.1.orderEmbOfFin S.2 j) : ℂ[X]) %ₘ Ω).degree < (q : WithBot ℕ) := fun j => by
    rw [← hΩd, ← Polynomial.degree_eq_natDegree hΩm.ne_zero]
    exact Polynomial.degree_modByMonic_lt _ hΩm
  have hproj_eq : extProj Ω q r (evalWedgeR (fun j : Fin r => Polynomial.X ^ (S.1.orderEmbOfFin S.2 j))) =
      extProj Ω q r (evalWedgeR (fun j : Fin r => (Polynomial.X ^ (S.1.orderEmbOfFin S.2 j)) %ₘ Ω)) := by
    ext L; rw [extProj_evalWedge, extProj_evalWedge]
    congr 1; ext i j; simp [modByMonic_idem hΩm]
  change extProj Ω q (r + 1) (Ttilde r (Finsupp.single S 1)) K =
    extProj Ω q (r + 1) (Ttilde r (extLift q r (extProj Ω q r (Finsupp.single S 1)))) K
  rw [hS_eq, hproj_eq, hlift_mod _ hdeg_mod, hmod_inv]

/-- Explicit truncation formula at the nilpotent specialization `Ω = t^q`. -/
lemma extProj_X_pow (q r : ℕ) (ω : ExtPoly r) (K : SubFin q r) :
    extProj (Polynomial.X ^ q) q r ω K =
      ω ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩ := by
  have hΩm : (Polynomial.X ^ q : ℂ[X]).Monic := Polynomial.monic_X_pow q
  have hΩd : (Polynomial.X ^ q : ℂ[X]).natDegree = q := Polynomial.natDegree_X_pow q
  induction ω using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single S c =>
    simp only [extProj, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
      Pi.smul_apply, smul_eq_mul, extProjBasis, Finsupp.single_apply]
    by_cases hS : S = ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩
    · subst hS
      rw [if_pos rfl]
      have h1 := congrFun (extProj_comp_extLift hΩm hΩd r (Pi.single K 1)) K
      simp only [Pi.single_eq_same, extLift, LinearMap.coe_mk, AddHom.coe_mk] at h1
      rw [Finset.sum_eq_single K (fun L _ hne => by simp [Pi.single_eq_of_ne hne]) (fun h => absurd (Finset.mem_univ K) h)] at h1
      have hdet1 : (Matrix.of fun i j : Fin r =>
            (((Polynomial.X : ℂ[X]) ^ ((K.1.map Fin.valEmbedding).orderEmbOfFin (by rw [Finset.card_map, K.2]) j)) %ₘ (Polynomial.X ^ q : ℂ[X])).coeff
              (K.1.orderEmbOfFin K.2 i).1).det = 1 := by
        simpa [extProj, extProjBasis, subFinToSubNat] using h1
      rw [hdet1, mul_one]
    · rw [if_neg hS]
      by_cases hlt : ∀ x ∈ S.1, x < q
      · let L : SubFin q r :=
          ⟨S.1.attach.image fun x => ⟨x.1, hlt x.1 x.2⟩, by
            rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
                Finset.card_attach, S.2]⟩
        have hLS : S = ⟨L.1.map Fin.valEmbedding, by rw [Finset.card_map, L.2]⟩ := by
          apply Subtype.ext; ext x; simp only [L, Finset.mem_map, Finset.mem_image, Finset.mem_attach,
            Subtype.exists, Fin.valEmbedding_apply, true_and]
          constructor
          · intro hx; exact ⟨⟨x, hlt x hx⟩, ⟨x, hx, rfl⟩, rfl⟩
          · rintro ⟨a, ⟨y, hy, hya⟩, hax⟩
            have hyx : y = x := by rw [← hax, ← hya]
            exact hyx ▸ hy
        have hLK : L ≠ K := fun h => hS (h ▸ hLS)
        have h0 := congrFun (extProj_comp_extLift hΩm hΩd r (Pi.single L 1)) K
        simp only [Pi.single_eq_of_ne hLK.symm, extLift, LinearMap.coe_mk, AddHom.coe_mk] at h0
        rw [Finset.sum_eq_single L (fun M _ hne => by simp [Pi.single_eq_of_ne hne]) (fun h => absurd (Finset.mem_univ L) h)] at h0
        rw [hLS]
        have hdet0 : (Matrix.of fun i j : Fin r =>
              (((Polynomial.X : ℂ[X]) ^ ((L.1.map Fin.valEmbedding).orderEmbOfFin (by rw [Finset.card_map, L.2]) j)) %ₘ (Polynomial.X ^ q : ℂ[X])).coeff
                (K.1.orderEmbOfFin K.2 i).1).det = 0 := by
          simpa [extProj, extProjBasis, subFinToSubNat] using h0
        rw [hdet0, mul_zero]
      · push_neg at hlt
        obtain ⟨x, hxS, hxq⟩ := hlt
        have hmem : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hxS
        obtain ⟨j, hj⟩ := hmem
        have hmod0 : (Polynomial.X ^ (S.1.orderEmbOfFin S.2 j) : ℂ[X]) %ₘ (Polynomial.X ^ q) = 0 := by
          rw [hj, Polynomial.modByMonic_eq_zero_iff_dvd hΩm]
          exact pow_dvd_pow Polynomial.X hxq
        have hdet0 : (Matrix.of fun i t : Fin r =>
              (((Polynomial.X : ℂ[X]) ^ (S.1.orderEmbOfFin S.2 t)) %ₘ (Polynomial.X ^ q : ℂ[X])).coeff
                (K.1.orderEmbOfFin K.2 i).1).det = 0 :=
          Matrix.det_eq_zero_of_column_eq_zero j fun i => by simp [Matrix.of_apply, hmod0]
        rw [hdet0, mul_zero]

/-! ## Section 3: Alternating Polynomials, Similarity to `T_r^{signless}(α)`, `K_r ≃ ker T̃_r`, and Shuffle Derivation -/

/-- Alternating monomial basis polynomial `det [X_i^{s_j}]` for `S = {s_0 < ⋯ < s_{r-1}}`. -/
def altBasisPoly (r : ℕ) (S : SubNat r) : MvPolynomial (Fin r) ℂ :=
  (Matrix.of fun i j : Fin r => (MvPolynomial.X i) ^ (S.1.orderEmbOfFin S.2 j)).det

/-- Linear map `altPoly r : ⋀^r ℂ[t] → ℂ[x_0, ..., x_{r-1}]` sending `t^{s_0} ∧ ⋯ ∧ t^{s_{r-1}}` to `det[x_i^{s_j}]`. -/
def altPoly (r : ℕ) : ExtPoly r →ₗ[ℂ] MvPolynomial (Fin r) ℂ :=
  Finsupp.lsum ℂ fun S => LinearMap.smulRight LinearMap.id (altBasisPoly r S)

lemma altPoly_single (r : ℕ) (S : SubNat r) (c : ℂ) :
    altPoly r (Finsupp.single S c) = c • altBasisPoly r S := by
  simp [altPoly]

/-- Increasing-monomial coefficient extraction proves `altPoly r` is injective. -/
lemma altPoly_injective (r : ℕ) : Function.Injective (altPoly r) := by
  rw [injective_iff_map_eq_zero]
  intro ω hω
  ext T
  let mT : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => T.1.orderEmbOfFin T.2 i)
  have hcoeff : ∀ S : SubNat r, MvPolynomial.coeff mT (altBasisPoly r S) = if S = T then 1 else 0 := by
    intro S
    simp only [altBasisPoly, Matrix.det_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
      zsmul_eq_mul, Matrix.of_apply]
    have hprod_coeff : ∀ σ : Equiv.Perm (Fin r),
        MvPolynomial.coeff mT (∏ j : Fin r, (MvPolynomial.X (σ j) : MvPolynomial (Fin r) ℂ) ^ (S.1.orderEmbOfFin S.2 j)) =
        if σ = 1 ∧ S = T then 1 else 0 := by
      intro σ
      have hmon : (∏ j : Fin r, (MvPolynomial.X (σ j) : MvPolynomial (Fin r) ℂ) ^ (S.1.orderEmbOfFin S.2 j)) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => S.1.orderEmbOfFin S.2 (σ.symm i))) (1 : ℂ) := by
        have h1 : ∀ j : Fin r, (MvPolynomial.X (σ j) : MvPolynomial (Fin r) ℂ) ^ (S.1.orderEmbOfFin S.2 j) =
            MvPolynomial.monomial (Finsupp.single (σ j) (S.1.orderEmbOfFin S.2 j)) (1 : ℂ) := fun j => by
          rw [MvPolynomial.X_pow_eq_monomial]
        simp_rw [h1]
        have hprod : ∏ j : Fin r, MvPolynomial.monomial (Finsupp.single (σ j) (S.1.orderEmbOfFin S.2 j)) (1 : ℂ) =
            MvPolynomial.monomial (∑ j : Fin r, Finsupp.single (σ j) (S.1.orderEmbOfFin S.2 j)) (1 : ℂ) := by
          clear h1
          have hgen : ∀ (s : Finset (Fin r)) (f : Fin r → Fin r →₀ ℕ),
              ∏ j ∈ s, MvPolynomial.monomial (f j) (1 : ℂ) = MvPolynomial.monomial (∑ j ∈ s, f j) (1 : ℂ) := by
            intro s f
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.monomial_mul, one_mul]
          exact hgen Finset.univ _
        rw [hprod]
        refine congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) (Finsupp.ext fun i => ?_)
        simp only [Finsupp.finset_sum_apply, Finsupp.single_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [Finset.sum_eq_single (σ.symm i)]
        · simp
        · intro j _ hne; exact if_neg (fun h => hne (by rw [← h, Equiv.symm_apply_apply]))
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmon, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.equivFunOnFinite.symm (fun i => S.1.orderEmbOfFin S.2 (σ.symm i)) = mT ↔ σ = 1 ∧ S = T := by
        constructor
        · intro heq
          have hfun : ∀ i : Fin r, S.1.orderEmbOfFin S.2 (σ.symm i) = T.1.orderEmbOfFin T.2 i := fun i => by
            have := congrArg (fun f : Fin r →₀ ℕ => f i) heq
            simpa [mT, Finsupp.equivFunOnFinite_symm_apply_apply] using this
          have hσ_sm : StrictMono σ.symm := fun a b hab =>
            (S.1.orderEmbOfFin S.2).lt_iff_lt.mp (by rw [hfun a, hfun b]; exact (T.1.orderEmbOfFin T.2).strictMono hab)
          have hσ_eq : σ.symm = 1 := by
            have he := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin r)))
              (by rw [Finset.card_univ, Fintype.card_fin]) (fun _ => Finset.mem_univ _) hσ_sm
            have hid := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin r)))
              (by rw [Finset.card_univ, Fintype.card_fin]) (fun _ => Finset.mem_univ _) strictMono_id
            ext i; exact congrArg Fin.val (congrFun (he.trans hid.symm) i)
          have hσ1 : σ = 1 := by rw [← Equiv.symm_symm σ, hσ_eq]; rfl
          refine ⟨hσ1, Subtype.ext ?_⟩
          ext x
          change x ∈ (S.1 : Set ℕ) ↔ x ∈ (T.1 : Set ℕ)
          rw [← Finset.range_orderEmbOfFin S.1 S.2, ← Finset.range_orderEmbOfFin T.1 T.2]
          simp only [Set.mem_range]
          constructor
          · rintro ⟨j, rfl⟩; exact ⟨j, by simpa [hσ_eq] using (hfun j).symm⟩
          · rintro ⟨j, rfl⟩; exact ⟨j, by simpa [hσ_eq] using hfun j⟩
        · rintro ⟨rfl, rfl⟩; rfl
      by_cases h : σ = 1 ∧ S = T
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    simp_rw [hprod_coeff]
    by_cases hST : S = T
    · subst hST
      rw [if_pos rfl, Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
      · simp
      · intro σ _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hST]
      exact Finset.sum_eq_zero fun σ _ => by simp [hST]
  have h0 : MvPolynomial.coeff mT (altPoly r ω) = 0 := by rw [hω, MvPolynomial.coeff_zero]
  rw [altPoly, Finsupp.lsum_apply, Finsupp.sum, MvPolynomial.coeff_sum] at h0
  simp only [LinearMap.smulRight_apply, LinearMap.id_apply, MvPolynomial.coeff_smul, smul_eq_mul, hcoeff] at h0
  by_cases hT : T ∈ ω.support
  · rw [Finset.sum_eq_single T (fun S _ hne => by simp [hne]) (fun h => absurd hT h), if_pos rfl, mul_one] at h0
    exact h0
  · exact Finsupp.notMem_support_iff.mp hT

/-- Evaluation of `altPoly r (evalWedgeR v)` at `x : Fin r → ℂ` equals `det [v_j(x_i)]`. -/
lemma altPoly_evalWedge_eval {r : ℕ} (v : Fin r → ℂ[X]) (x : Fin r → ℂ) :
    MvPolynomial.eval x (altPoly r (evalWedgeR v)) =
      (Matrix.of fun i j : Fin r => (v j).eval (x i)).det := by
  -- Identical multilinearity + column-0 expansion to `extProj_evalWedge`, with `eval (x i)` replacing `(%ₘ Ω).coeff`!
  induction r with
  | zero =>
    simp [evalWedgeR, altPoly, altBasisPoly, Matrix.det_isEmpty]
  | succ r ih =>
    have hmono : ∀ (m : ℕ) (u : Fin r → ℂ[X]),
        MvPolynomial.eval x (altPoly (r + 1) (wedgeMono m (evalWedgeR u))) =
          (Matrix.of fun i j : Fin (r + 1) => (Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ m) u j).eval (x i)).det := by
      intro m u
      have hbasis : ∀ S : SubNat r,
          MvPolynomial.eval x (altPoly (r + 1) (wedgeMonoBasis m S)) =
            (Matrix.of fun i j : Fin (r + 1) =>
              (Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ m) (fun t => Polynomial.X ^ (S.1.orderEmbOfFin S.2 t)) j).eval (x i)).det := by
        intro S
        unfold wedgeMonoBasis
        by_cases hm : m ∉ S.1
        · rw [dif_pos hm, map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, altPoly_single, one_smul]
          simp only [altBasisPoly, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_apply,
            Matrix.of_apply, map_pow, MvPolynomial.eval_X]
          let T : SubNat (r + 1) := ⟨insert m S.1, by rw [Finset.card_insert_of_notMem hm, S.2]⟩
          have hmem : m ∈ Set.range (T.1.orderEmbOfFin T.2) := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self m S.1
          obtain ⟨r₀, hr₀⟩ := hmem
          have hr0_val : r₀.1 = (S.1.filter (· < m)).card := by
            have himg : S.1.filter (· < m) = (Finset.univ.filter fun s : Fin (r + 1) => s < r₀).image (T.1.orderEmbOfFin T.2) := by
              ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hyS, hlt⟩
                have hym : y ∈ Set.range (T.1.orderEmbOfFin T.2) := by
                  rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem hyS
                obtain ⟨s, rfl⟩ := hym
                exact ⟨s, (T.1.orderEmbOfFin T.2).lt_iff_lt.mp (hr₀.symm ▸ hlt), rfl⟩
              · rintro ⟨s, hs, rfl⟩
                have hlt := (T.1.orderEmbOfFin T.2).lt_iff_lt.mpr hs
                rw [hr₀] at hlt
                exact ⟨(Finset.mem_insert.mp (Finset.orderEmbOfFin_mem T.1 T.2 s)).resolve_left (ne_of_lt hlt), hlt⟩
            rw [himg, Finset.card_image_of_injective _ (T.1.orderEmbOfFin T.2).injective]
            have hfin : (Finset.univ.filter fun s : Fin (r + 1) => s < r₀) = (Finset.range r₀.1).attach.image
                (fun t => ⟨t.1, lt_trans (Finset.mem_range.mp t.2) r₀.2⟩) := by
              ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              exact ⟨fun hs => ⟨s.1, hs, Fin.ext rfl⟩, fun ⟨t, ht, hst⟩ => hst ▸ ht⟩
            rw [hfin, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Finset.card_range]
          have hrel : ∀ s : Fin r, T.1.orderEmbOfFin T.2 (r₀.succAbove s) = S.1.orderEmbOfFin S.2 s := by
            have hsm : StrictMono (fun s : Fin r => T.1.orderEmbOfFin T.2 (r₀.succAbove s)) :=
              (T.1.orderEmbOfFin T.2).strictMono.comp (Fin.strictMono_succAbove r₀)
            have hmemS : ∀ s : Fin r, T.1.orderEmbOfFin T.2 (r₀.succAbove s) ∈ S.1 := fun s =>
              (Finset.mem_insert.mp (Finset.orderEmbOfFin_mem T.1 T.2 _)).resolve_left
                (fun h => Fin.succAbove_ne r₀ s ((T.1.orderEmbOfFin T.2).injective (h.trans hr₀.symm)))
            intro s; exact congrFun (Finset.orderEmbOfFin_unique S.2 hmemS hsm) s
          let σ : Equiv.Perm (Fin (r + 1)) :=
            Equiv.ofBijective (Fin.cons r₀ r₀.succAbove) (Finite.injective_iff_bijective.mp fun a b h => by
              cases a using Fin.cases with
              | zero => cases b using Fin.cases with
                | zero => rfl
                | succ t => simp only [Fin.cons_zero, Fin.cons_succ] at h; exact absurd h.symm (Fin.succAbove_ne r₀ t)
              | succ s => cases b using Fin.cases with
                | zero => simp only [Fin.cons_zero, Fin.cons_succ] at h; exact absurd h (Fin.succAbove_ne r₀ s)
                | succ t => simp only [Fin.cons_succ] at h; exact congrArg Fin.succ (Fin.succAbove_right_injective h))
          have hsub : (Matrix.of fun i j : Fin (r + 1) =>
                (Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ m) (fun t => Polynomial.X ^ (S.1.orderEmbOfFin S.2 t)) j).eval (x i)) =
              (Matrix.of fun i j : Fin (r + 1) => (x i) ^ (T.1.orderEmbOfFin T.2 j)).submatrix id σ := by
            ext i j; cases j using Fin.cases with
            | zero => simp [σ, hr₀]
            | succ s => simp [σ, hrel s]
          rw [hsub, Matrix.det_permute', ← hr0_val]
          have hsig : (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ r₀.1 := by
            have hfact : ∀ (k : ℕ) (hk : k < r + 1) (ρ : Equiv.Perm (Fin (r + 1))),
                (∀ z, ρ z = Fin.cons (α := fun _ => Fin (r + 1)) ⟨k, hk⟩ (Fin.succAbove ⟨k, hk⟩) z) →
                (Equiv.Perm.sign ρ : ℤ) = (-1 : ℤ) ^ k := by
              intro k
              induction k with
              | zero =>
                intro hk ρ hρ
                have h1 : ρ = 1 := Equiv.ext fun z => by
                  rw [hρ z]; cases z using Fin.cases with | zero => simp | succ s => simp [Fin.succAbove]
                simp [h1]
              | succ k ihk =>
                intro hk ρ hρ
                let a' : Fin (r + 1) := ⟨k, by omega⟩
                let b' : Fin (r + 1) := ⟨k + 1, hk⟩
                have hab : a' ≠ b' := fun h => by have := congrArg Fin.val h; simp [a', b'] at this
                let ρ' : Equiv.Perm (Fin (r + 1)) := Equiv.swap a' b' * ρ
                have hρ'_eq : ∀ z, ρ' z = Fin.cons (α := fun _ => Fin (r + 1)) a' a'.succAbove z := by
                  intro z; change Equiv.swap a' b' (ρ z) = _; rw [hρ z]
                  cases z using Fin.cases with
                  | zero => simp [a', b']
                  | succ s =>
                    simp only [Fin.cons_succ, Fin.succAbove]
                    by_cases hsk : s.1 < k
                    · rw [if_pos (show s.castSucc < b' from by simp [Fin.lt_def, b']; omega),
                          if_pos (show s.castSucc < a' from by simp [Fin.lt_def, a']; omega)]
                      exact Equiv.swap_apply_of_ne_of_ne
                        (fun h => by have := congrArg Fin.val h; simp [a'] at this; omega)
                        (fun h => by have := congrArg Fin.val h; simp [b'] at this; omega)
                    · by_cases hse : s.1 = k
                      · rw [if_pos (show s.castSucc < b' from by simp [Fin.lt_def, b']; omega),
                            if_neg (show ¬ s.castSucc < a' from by simp [Fin.lt_def, a']; omega)]
                        have : s.castSucc = a' := Fin.ext hse
                        rw [this, Equiv.swap_apply_left]; exact Fin.ext (by simp [b', hse])
                      · rw [if_neg (show ¬ s.castSucc < b' from by simp [Fin.lt_def, b']; omega),
                            if_neg (show ¬ s.castSucc < a' from by simp [Fin.lt_def, a']; omega)]
                        exact Equiv.swap_apply_of_ne_of_ne
                          (fun h => by have := congrArg Fin.val h; simp [a'] at this; omega)
                          (fun h => by have := congrArg Fin.val h; simp [b'] at this; omega)
                have hhmul : ρ = Equiv.swap a' b' * ρ' := by simp [ρ', ← mul_assoc]
                rw [hhmul, map_mul, Equiv.Perm.sign_swap hab, Units.val_mul, Units.val_neg, Units.val_one,
                    ihk (by omega) ρ' hρ'_eq, pow_succ]
                ring
            exact hfact r₀.1 r₀.2 σ fun _ => rfl
          rw [hsig]
          have hmap_eq : (Matrix.of fun i j : Fin (r + 1) => (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℂ) ^ (T.1.orderEmbOfFin T.2 j)).map (MvPolynomial.eval x) =
              Matrix.of fun i j : Fin (r + 1) => (x i) ^ (T.1.orderEmbOfFin T.2 j) := by
            ext i j; simp
          rw [hmap_eq]; push_cast; rfl
        · rw [dif_neg hm, map_zero, map_zero]
          have hmS : m ∈ S.1 := Classical.not_not.mp hm
          have hmem : m ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hmS
          obtain ⟨t, ht⟩ := hmem
          symm
          exact Matrix.det_zero_of_column_eq (Fin.succ_ne_zero t).symm fun i => by simp [ht]
      have hcol0 : ∀ ω : ExtPoly r,
          MvPolynomial.eval x (altPoly (r + 1) (wedgeMono m ω)) =
            ∑ i : Fin (r + 1), (-1 : ℂ) ^ i.1 * (x i) ^ m * MvPolynomial.eval (x ∘ i.succAbove) (altPoly r ω) := by
        intro ω
        induction ω using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb, mul_add, Finset.sum_add_distrib]
        | single S c =>
          rw [wedgeMonoR_single, map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hbasis S, Matrix.det_succ_column_zero]
          simp only [altPoly_single, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, altBasisPoly, RingHom.map_det,
            RingHom.mapMatrix_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsubM : (Matrix.of fun a b : Fin (r + 1) =>
                (Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ m) (fun t => Polynomial.X ^ (S.1.orderEmbOfFin S.2 t)) b).eval (x a)).submatrix
                i.succAbove Fin.succ =
              (Matrix.of fun a b : Fin r => (MvPolynomial.X a : MvPolynomial (Fin r) ℂ) ^ (S.1.orderEmbOfFin S.2 b)).map (MvPolynomial.eval (x ∘ i.succAbove)) := by
            ext a b; simp
          rw [hsubM]; simp only [Matrix.of_apply, Fin.cons_zero, Polynomial.eval_pow, Polynomial.eval_X]; ring
      rw [hcol0 (evalWedgeR u), Matrix.det_succ_column_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih u (x ∘ i.succAbove)]
      have hsubM : (Matrix.of fun a b : Fin (r + 1) => (Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ m) u b).eval (x a)).submatrix
            i.succAbove Fin.succ =
          Matrix.of fun a b : Fin r => (u b).eval (x (i.succAbove a)) := by
        ext a b; simp
      rw [hsubM]; simp
    have hcons : v = Fin.cons (α := fun _ => ℂ[X]) (v 0) (fun t => v t.succ) := by funext j; cases j using Fin.cases <;> rfl
    change MvPolynomial.eval x (altPoly (r + 1) (wedgePolyR (v 0) (evalWedgeR (fun t => v t.succ)))) = _
    conv_rhs => rw [hcons]
    rw [wedgePolyR, LinearMap.coe_sum, Finset.sum_apply, map_sum, map_sum]
    simp_rw [LinearMap.smul_apply, map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hmono, Matrix.det_succ_column_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hev0 : (v 0).eval (x i) = ∑ m ∈ (v 0).support, (v 0).coeff m * (x i) ^ m := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow (v 0)]
      simp [Polynomial.eval_finset_sum]
    simp only [Matrix.of_apply, Fin.cons_zero]
    rw [hev0, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsub_eq : (Matrix.of fun a b : Fin (r + 1) =>
          (Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ m) (fun t => v t.succ) b).eval (x a)).submatrix i.succAbove Fin.succ =
        (Matrix.of fun a b : Fin (r + 1) =>
          (Fin.cons (α := fun _ => ℂ[X]) (v 0) (fun t => v t.succ) b).eval (x a)).submatrix i.succAbove Fin.succ := by
      ext a b; simp
    rw [hsub_eq]; simp; ring

/-- Master alternating evaluation identity for `Ttilde`:
`altPoly_{r+1}(T̃_r ω)(x) = ∑_a (-1)^a ω'_{x \setminus a}(x_a) · altPoly_r(ω)(x_{\setminus a})`. -/
theorem altPoly_Ttilde_eval {r : ℕ} (hr : 1 ≤ r) (ω : ExtPoly r) (x : Fin (r + 1) → ℂ) :
    MvPolynomial.eval x (altPoly (r + 1) (Ttilde r ω)) =
      ∑ a : Fin (r + 1), (-1 : ℂ) ^ a.1 *
        (Polynomial.derivative (∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (x b)))).eval (x a) *
        MvPolynomial.eval (x ∘ a.succAbove) (altPoly r ω) := by
  -- Helper identity: `[u^{r-1}]( (∑_{k < r} (k+1) u^k z^k) * ∏_{j : Fin r} (1 - u y_j) ) = (derivative ∏ (X - y_j)).eval z`.
  have hpoly_coeff : ∀ (z : ℂ) (y : Fin r → ℂ),
      ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r),
        (-1 : ℂ) ^ B.card * ((r - B.card : ℕ) : ℂ) * z ^ (r - 1 - B.card) * (∏ j ∈ B, y j) =
      (Polynomial.derivative (∏ j : Fin r, (Polynomial.X - Polynomial.C (y j)))).eval z := by
    intro z y
    -- Prove generally for any `n : ℕ` and `y : Fin n → ℂ` via `∏ (X - y_j) = ∑_{B ⊆ univ} (-1)^|B| (∏_{j ∈ B} y_j) X^{n - |B|}`!
    have hexp : ∀ (n : ℕ) (w : Fin n → ℂ),
        ∏ j : Fin n, (Polynomial.X - Polynomial.C (w j)) =
          ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
            Polynomial.C ((-1 : ℂ) ^ B.card * ∏ j ∈ B, w j) * Polynomial.X ^ (n - B.card) := by
      intro n w
      have h1 : ∏ j : Fin n, (Polynomial.X - Polynomial.C (w j)) =
          ∏ j ∈ (Finset.univ : Finset (Fin n)), (Polynomial.C (-w j) + Polynomial.X) :=
        Finset.prod_congr rfl fun j _ => by rw [map_neg, sub_eq_add_neg, add_comm]
      rw [h1, Finset.prod_add]
      refine Finset.sum_congr rfl fun B hB => ?_
      have hcard_sdiff : (Finset.univ \ B).card = n - B.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_const, hcard_sdiff, ← map_prod]
      congr 1; congr 1
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by ring
    rw [hexp r y, map_sum, Polynomial.eval_finset_sum]
    have hsplit : (Finset.univ : Finset (Fin r)).powerset =
        insert Finset.univ ((Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r)) := by
      ext B; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter, Finset.subset_univ, true_and, true_iff]
      by_cases hB : B = Finset.univ
      · exact Or.inl hB
      · right
        have hlt : B.card < (Finset.univ : Finset (Fin r)).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ B, hB⟩)
        simpa [Fintype.card_fin] using hlt
    conv_rhs => rw [hsplit, Finset.sum_insert (by simp)]
    have huniv0 : (Polynomial.derivative (Polynomial.C ((-1 : ℂ) ^ (Finset.univ : Finset (Fin r)).card * ∏ j ∈ Finset.univ, y j) *
        Polynomial.X ^ (r - (Finset.univ : Finset (Fin r)).card))).eval z = 0 := by
      rw [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one, Polynomial.derivative_C, Polynomial.eval_zero]
    rw [huniv0, zero_add]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hBlt : B.card < r := (Finset.mem_filter.mp hB).2
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        show r - B.card - 1 = r - 1 - B.card by omega]
    ring
  induction ω using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, hu, hv, mul_add, Finset.sum_add_distrib]
  | single S c =>
    rw [TtildeR_single, map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        altPoly_single, TtildeBasis_eq_evalWedge hr S, map_sum, map_sum]
    simp_rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    have hlhs : ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r),
          MvPolynomial.eval x (altPoly (r + 1)
            (((-1 : ℂ) ^ B.card * ((r - B.card : ℕ) : ℂ)) •
              wedgeMono (r - 1 - B.card)
                (evalWedgeR (fun j : Fin r =>
                  Polynomial.X ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0))))) =
        ∑ a : Fin (r + 1), (-1 : ℂ) ^ a.1 *
          (∑ B ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r),
            (-1 : ℂ) ^ B.card * ((r - B.card : ℕ) : ℂ) * (x a) ^ (r - 1 - B.card) *
              (∏ j ∈ B, x (a.succAbove j))) *
          MvPolynomial.eval (x ∘ a.succAbove) (altBasisPoly r S) := by
      -- For each `B`, expand `det [x_a^{r-1-|B|} | x_a^{s_j + 1_{j∈B}}]` along column `0`, then swap sums!
      have hterm : ∀ B ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r),
          MvPolynomial.eval x (altPoly (r + 1)
            (((-1 : ℂ) ^ B.card * ((r - B.card : ℕ) : ℂ)) •
              wedgeMono (r - 1 - B.card)
                (evalWedgeR (fun j : Fin r =>
                  Polynomial.X ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0))))) =
          ∑ a : Fin (r + 1), (-1 : ℂ) ^ a.1 *
            ((-1 : ℂ) ^ B.card * ((r - B.card : ℕ) : ℂ) * (x a) ^ (r - 1 - B.card)) *
            (Matrix.of fun i j : Fin r => (x (a.succAbove i)) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)).det := by
        intro B _
        rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
        have hw : wedgeMono (r - 1 - B.card)
            (evalWedgeR (fun j : Fin r => (Polynomial.X : ℂ[X]) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0))) =
            evalWedgeR (Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ (r - 1 - B.card))
              (fun j : Fin r => Polynomial.X ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0))) := by
          simp [evalWedgeR, wedgePolyR_X_pow]
        rw [hw, altPoly_evalWedge_eval, Matrix.det_succ_column_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsubM : (Matrix.of fun i j : Fin (r + 1) =>
              (Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ (r - 1 - B.card))
                (fun t : Fin r => Polynomial.X ^ (S.1.orderEmbOfFin S.2 t + if t ∈ B then 1 else 0)) j).eval (x i)).submatrix
              a.succAbove Fin.succ =
            Matrix.of fun i j : Fin r => (x (a.succAbove i)) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0) := by
          ext i j; simp
        rw [hsubM]; simp; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      -- Notice that for fixed `a`, summing over `B` of `(-1)^|B| (r - |B|) x_a^{r-1-|B|} det [y_i^{s_j + 1_{j∈B}}]`
      -- equals `∑_{|B|<r} (-1)^|B| (r-|B|) x_a^{r-1-|B|} (∏_{j∈B} y_j) det [y_i^{s_j}]`!
      -- Why? Because for ANY `k < r`, `∑_{|B| = k} det [y_i^{s_j + 1_{j∈B}}] = e_k(y) * det [y_i^{s_j}]` (Pieri/diagonal-scale identity)!
      -- Proof of `∑_{|B| = k} det [y_i^{s_j + 1_{j∈B}}] = (∑_{|B|=k} ∏_{j∈B} y_j) * det [y_i^{s_j}]`:
      -- Expand `det [ (1 + u y_i) y_i^{s_j} ]` BOTH by rows (`∏_i (1 + u y_i) det[y_i^{s_j}]`) AND by columns (`∑_B u^{|B|} det[y_i^{s_j + 1_{j∈B}}]`)!
      let y : Fin r → ℂ := x ∘ a.succAbove
      have hpieri : ∀ k : ℕ, k < r →
          ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k,
            (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)).det =
          (∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k, ∏ j ∈ B, y j) *
            (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).det := by
        intro k _
        -- Compare coefficient of `Polynomial.X ^ k` in `det_poly : ℂ[X]`!
        let M_poly : Matrix (Fin r) (Fin r) ℂ[X] :=
          Matrix.of fun i j => (1 + Polynomial.C (y i) * Polynomial.X) * Polynomial.C ((y i) ^ (S.1.orderEmbOfFin S.2 j))
        -- 1. Row scaling: `M_poly = diagonal (1 + y_i X) * M_0`!
        have hrow : M_poly.det = (∏ i : Fin r, (1 + Polynomial.C (y i) * Polynomial.X)) *
            Polynomial.C (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).det := by
          have hfac : M_poly = Matrix.diagonal (fun i => 1 + Polynomial.C (y i) * Polynomial.X) *
              (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).map Polynomial.C := by
            ext i j; simp [M_poly, Matrix.diagonal_mul]
          rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
          congr 1
          exact (RingHom.map_det Polynomial.C _).symm
        have hcol : M_poly.det = ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset,
            Polynomial.C (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)).det *
              Polynomial.X ^ B.card := by
          rw [Matrix.det_apply]
          have hterm_σ : ∀ σ : Equiv.Perm (Fin r),
              ∏ j : Fin r, M_poly (σ j) j =
                ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset,
                  Polynomial.C (∏ j : Fin r, (y (σ j)) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)) *
                    Polynomial.X ^ B.card := by
            intro σ
            have h1 : ∀ j : Fin r, M_poly (σ j) j =
                Polynomial.C ((y (σ j)) ^ (S.1.orderEmbOfFin S.2 j + 1)) * Polynomial.X +
                  Polynomial.C ((y (σ j)) ^ (S.1.orderEmbOfFin S.2 j)) := fun j => by
              simp only [M_poly, Matrix.of_apply, pow_succ, map_mul]; ring
            simp_rw [h1, Finset.prod_add]
            refine Finset.sum_congr rfl fun B hB => ?_
            have hX : ∏ j ∈ B, (Polynomial.C ((y (σ j)) ^ (S.1.orderEmbOfFin S.2 j + 1)) * Polynomial.X) =
                Polynomial.C (∏ j ∈ B, (y (σ j)) ^ (S.1.orderEmbOfFin S.2 j + 1)) * Polynomial.X ^ B.card := by
              rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const]
            have hY : ∏ j ∈ Finset.univ \ B, Polynomial.C ((y (σ j)) ^ (S.1.orderEmbOfFin S.2 j)) =
                Polynomial.C (∏ j ∈ Finset.univ \ B, (y (σ j)) ^ (S.1.orderEmbOfFin S.2 j)) := by
              rw [map_prod]
            rw [hX, hY, mul_right_comm, ← map_mul]
            congr 1; congr 1
            conv_rhs => rw [← Finset.prod_sdiff (Finset.subset_univ B), mul_comm]
            congr 1
            · exact Finset.prod_congr rfl fun j hj => by rw [if_pos hj]
            · exact Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.mem_sdiff.mp hj).2, add_zero]
          simp_rw [hterm_σ, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [Matrix.det_apply, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← map_intCast (Polynomial.C : ℂ →+* ℂ[X]), ← map_mul]
          rfl
        have hprod_exp : ∏ i : Fin r, (1 + Polynomial.C (y i) * Polynomial.X) =
            ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset,
              Polynomial.C (∏ j ∈ B, y j) * Polynomial.X ^ B.card := by
          have h1 : ∏ i : Fin r, (1 + Polynomial.C (y i) * Polynomial.X) =
              ∏ i : Fin r, (Polynomial.C (y i) * Polynomial.X + 1) :=
            Finset.prod_congr rfl fun i _ => add_comm _ _
          rw [h1, Finset.prod_add]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, map_prod, Finset.prod_const]
        have hcoeff_eq := congrArg (fun P : ℂ[X] => P.coeff k) (hcol.symm.trans hrow)
        dsimp only at hcoeff_eq
        rw [hprod_exp, Finset.sum_mul, Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff] at hcoeff_eq
        have hfilt_eq : ∀ (f : Finset (Fin r) → ℂ),
            ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset,
              (Polynomial.C (f B) * Polynomial.X ^ B.card).coeff k =
            ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k, f B := fun f => by
          have h1 : ∀ B, (Polynomial.C (f B) * Polynomial.X ^ B.card).coeff k = if B.card = k then f B else 0 := fun B => by
            rw [Polynomial.coeff_C_mul_X_pow]; simp [eq_comm]
          simp_rw [h1, ← Finset.sum_filter]
          congr 1; ext B; simp [Finset.mem_powersetCard]
        have hR : ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset,
            (Polynomial.C (∏ j ∈ B, y j) * Polynomial.X ^ B.card *
              Polynomial.C (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).det).coeff k =
            (∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k, ∏ j ∈ B, y j) *
              (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).det := by
          have h2 : ∀ B, Polynomial.C (∏ j ∈ B, y j) * Polynomial.X ^ B.card *
              Polynomial.C (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).det =
              Polynomial.C ((∏ j ∈ B, y j) * (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).det) *
                Polynomial.X ^ B.card := fun B => by rw [map_mul]; ring
          simp_rw [h2, hfilt_eq, Finset.sum_mul]
        rw [hfilt_eq, hR] at hcoeff_eq
        exact hcoeff_eq
      -- Group the `B` sum (`|B| < r`) by `k = |B| ∈ range r` and apply `hpieri`!
      have hgroup : ∀ (f : Finset (Fin r) → ℂ),
          ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r), f B =
          ∑ k ∈ Finset.range r, ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k, f B := fun f => by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range r)
          (fun B hB => Finset.mem_range.mpr (Finset.mem_filter.mp hB).2)]
        refine Finset.sum_congr rfl fun k hk => Finset.sum_congr ?_ (fun _ _ => rfl)
        ext B; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        exact ⟨fun ⟨_, hcard⟩ => hcard, fun hcard => ⟨hcard ▸ Finset.mem_range.mp hk, hcard⟩⟩
      rw [hgroup, hgroup]
      have hdet_eval : MvPolynomial.eval y (altBasisPoly r S) =
          (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).det := by
        rw [altBasisPoly, RingHom.map_det]; congr 1; ext i j; simp
      rw [hdet_eval, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkr : k < r := Finset.mem_range.mp hk
      have hpull1 : ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k,
            (-1 : ℂ) ^ a.1 * ((-1 : ℂ) ^ B.card * ((r - B.card : ℕ) : ℂ) * (x a) ^ (r - 1 - B.card)) *
              (Matrix.of fun i j : Fin r => (x (a.succAbove i)) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)).det =
          (-1 : ℂ) ^ a.1 * ((-1 : ℂ) ^ k * ((r - k : ℕ) : ℂ) * (x a) ^ (r - 1 - k)) *
            ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k,
              (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)).det := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.mp hB).2]; rfl
      have hpull2 : ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k,
            (-1 : ℂ) ^ B.card * ((r - B.card : ℕ) : ℂ) * (x a) ^ (r - 1 - B.card) * (∏ j ∈ B, x (a.succAbove j)) =
          ((-1 : ℂ) ^ k * ((r - k : ℕ) : ℂ) * (x a) ^ (r - 1 - k)) *
            ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k, ∏ j ∈ B, y j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.mp hB).2]; rfl
      rw [hpull1, hpull2, hpieri k hkr]; ring
    rw [hlhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hprod_erase : ∏ j : Fin r, (Polynomial.X - Polynomial.C (x (a.succAbove j))) =
        ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (x b)) := by
      refine Finset.prod_bij (fun j _ => a.succAbove j)
        (fun j _ => Finset.mem_erase.mpr ⟨Fin.succAbove_ne a j, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Fin.succAbove_right_injective h)
        (fun b hb => by
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hb)
          exact ⟨j, Finset.mem_univ j, rfl⟩)
        (fun _ _ => rfl)
    rw [hpoly_coeff (x a) (fun j => x (a.succAbove j)), hprod_erase]; ring

/-- Diagonal-scaled compound Vandermonde evaluation `evalExt q r α : ⋀^r ℂ[t] → (SubFin q r → ℂ)`. -/
def evalExt (q r : ℕ) (α : Fin q → ℂ) : ExtPoly r →ₗ[ℂ] (SubFin q r → ℂ) where
  toFun ω K := MvPolynomial.eval (α ∘ K.1.orderEmbOfFin K.2) (altPoly r ω) / subsetVandermonde α K.1
  map_add' u v := by ext K; simp [add_div]
  map_smul' c u := by ext K; simp [MvPolynomial.smul_eq_C_mul, mul_div_assoc]

/-- Exact intertwining `evalExt (r + 1) ∘ T̃_r = T_r^{signless}(α) ∘ evalExt r` (sign `+1`). -/
lemma evalExt_Ttilde {q r : ℕ} (hr : 1 ≤ r) {α : Fin q → ℂ} (hα : Function.Injective α) (ω : ExtPoly r) :
    evalExt q (r + 1) α (Ttilde r ω) = (complementOp q r α).mulVec (evalExt q r α ω) := by
  ext M
  simp only [evalExt, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, complementOp]
  rw [altPoly_Ttilde_eval hr ω (α ∘ M.1.orderEmbOfFin M.2), Finset.sum_div]
  -- Reindex the `K : SubFin q r` sum on RHS over `a : Fin (r + 1)` (`K = M \ {M.orderEmb a}`)!
  let Ssub : Finset (SubFin q r) := Finset.univ.filter fun K : SubFin q r => K.1 ⊆ M.1
  rw [← Finset.sum_subset (Finset.subset_univ Ssub) (fun K _ hK => by
    have hnot : ¬ K.1 ⊆ M.1 := by simpa [Ssub] using hK
    simp [hnot])]
  refine Finset.sum_bij (fun (a : Fin (r + 1)) _ =>
      (⟨M.1.erase (M.1.orderEmbOfFin M.2 a),
        by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem M.1 M.2 a), M.2]; omega⟩ : SubFin q r))
    ?_ ?_ ?_ ?_
  · intro a _; simp [Ssub, Finset.erase_subset]
  · intro a₁ _ a₂ _ hEq
    have h1 := congrArg Subtype.val hEq
    dsimp only at h1
    by_contra hne
    have hm1 : M.1.orderEmbOfFin M.2 a₁ ∈ M.1 := Finset.orderEmbOfFin_mem M.1 M.2 a₁
    have hne' : M.1.orderEmbOfFin M.2 a₁ ≠ M.1.orderEmbOfFin M.2 a₂ := (M.1.orderEmbOfFin M.2).injective.ne hne
    have : M.1.orderEmbOfFin M.2 a₁ ∈ M.1.erase (M.1.orderEmbOfFin M.2 a₂) := Finset.mem_erase.mpr ⟨hne', hm1⟩
    rw [← h1] at this; exact Finset.notMem_erase _ _ this
  · intro K hK
    have hsub : K.1 ⊆ M.1 := (Finset.mem_filter.mp hK).2
    obtain ⟨x, hxM, hxK, _, hMins⟩ := sdiff_singleton_of_subset hsub
    have hmem : x ∈ Set.range (M.1.orderEmbOfFin M.2) := by rw [Finset.range_orderEmbOfFin]; exact hxM
    obtain ⟨a, ha⟩ := hmem
    refine ⟨a, Finset.mem_univ a, Subtype.ext ?_⟩
    change M.1.erase (M.1.orderEmbOfFin M.2 a) = K.1
    rw [ha, hMins, Finset.erase_insert hxK]
  · intro a _
    dsimp only
    symm
    let xa := M.1.orderEmbOfFin M.2 a
    have hxa : xa ∈ M.1 := Finset.orderEmbOfFin_mem M.1 M.2 a
    let Ka : SubFin q r := ⟨M.1.erase xa, by rw [Finset.card_erase_of_mem hxa, M.2]; omega⟩
    have hsub : Ka.1 ⊆ M.1 := Finset.erase_subset xa M.1
    have hsdiff : M.1 \ Ka.1 = {xa} := by
      ext y; simp only [Ka, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
      exact ⟨fun ⟨hyM, hnot⟩ => by by_contra hne; exact hnot hne hyM, fun hy => ⟨hy ▸ hxa, fun hne _ => hne hy⟩⟩
    change (if Ka.1 ⊆ M.1 then ∑ a_1 ∈ M.1 \ Ka.1, ∑ b ∈ Ka.1, (α a_1 - α b)⁻¹ else 0) *
        (MvPolynomial.eval (α ∘ Ka.1.orderEmbOfFin Ka.2) (altPoly r ω) / subsetVandermonde α Ka.1) = _
    rw [if_pos hsub, hsdiff, Finset.sum_singleton]
    have hprod_eq : ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (α (M.1.orderEmbOfFin M.2 b))) =
        omegaPoly α Ka.1 := by
      unfold omegaPoly
      refine Finset.prod_bij (fun b _ => M.1.orderEmbOfFin M.2 b)
        (fun b hb => Finset.mem_erase.mpr ⟨(M.1.orderEmbOfFin M.2).injective.ne (Finset.ne_of_mem_erase hb),
          Finset.orderEmbOfFin_mem M.1 M.2 b⟩)
        (fun _ _ _ _ h => (M.1.orderEmbOfFin M.2).injective h)
        (fun c hc => by
          have ⟨hne, hcM⟩ := Finset.mem_erase.mp hc
          have hm : c ∈ Set.range (M.1.orderEmbOfFin M.2) := by rw [Finset.range_orderEmbOfFin]; exact hcM
          obtain ⟨b, rfl⟩ := hm
          exact ⟨b, Finset.mem_erase.mpr ⟨fun h => hne (h ▸ rfl), Finset.mem_univ b⟩, rfl⟩)
        (fun _ _ => rfl)
    have hderiv_log : (Polynomial.derivative (omegaPoly α Ka.1)).eval (α xa) =
        (omegaPoly α Ka.1).eval (α xa) * ∑ b ∈ Ka.1, (α xa - α b)⁻¹ := by
      have hgen : ∀ (S : Finset (Fin q)), (∀ b ∈ S, α xa ≠ α b) →
          (Polynomial.derivative (omegaPoly α S)).eval (α xa) =
            (omegaPoly α S).eval (α xa) * ∑ b ∈ S, (α xa - α b)⁻¹ := by
        intro S
        induction S using Finset.cons_induction with
        | empty => intro _; simp [omegaPoly]
        | cons u S hu ih =>
          intro hne
          have hne_u : α xa - α u ≠ 0 := sub_ne_zero.mpr (hne u (Finset.mem_cons_self u S))
          have hne_S : ∀ b ∈ S, α xa ≠ α b := fun b hb => hne b (Finset.mem_cons_of_mem hb)
          rw [show omegaPoly α (Finset.cons u S hu) = (Polynomial.X - Polynomial.C (α u)) * omegaPoly α S by
            unfold omegaPoly; exact Finset.prod_cons hu,
            Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul, Finset.sum_cons]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          rw [ih hne_S]
          have hinv : (α xa - α u) * (α xa - α u)⁻¹ = 1 := mul_inv_cancel₀ hne_u
          linear_combination -((omegaPoly α S).eval (α xa)) * hinv
      exact hgen Ka.1 fun b hb => hα.ne (Finset.ne_of_mem_erase hb).symm
    have hvan : subsetVandermonde α M.1 =
        (-1 : ℂ) ^ a.1 * (omegaPoly α Ka.1).eval (α xa) * subsetVandermonde α Ka.1 := by
      have hins : M.1 = insert xa Ka.1 := (Finset.insert_erase hxa).symm
      conv_lhs => rw [hins]
      rw [subsetVandermonde_insert α Ka.1 (Finset.notMem_erase xa M.1)]
      have hcard_lt : (Ka.1.filter fun c => c < xa).card = a.1 := by
        have hf : Ka.1.filter (fun c => c < xa) = M.1.filter (fun c => c < xa) := by
          ext c; simp only [Ka, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hcM⟩, hlt⟩ => ⟨hcM, hlt⟩, fun ⟨hcM, hlt⟩ => ⟨⟨ne_of_lt hlt, hcM⟩, hlt⟩⟩
        rw [hf, card_filter_lt_orderEmb M.1 M.2 a]
      rw [hcard_lt]
    have hcomp_ord : (α ∘ Ka.1.orderEmbOfFin Ka.2) = (α ∘ M.1.orderEmbOfFin M.2) ∘ a.succAbove := by
      funext j; exact congrArg α (orderEmb_erase M.1 M.2 a j)
    have hne_om : (omegaPoly α Ka.1).eval (α xa) ≠ 0 := by
      rw [omegaPoly_eval]
      exact Finset.prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hb).symm)
    have hne_v : subsetVandermonde α Ka.1 ≠ 0 := subsetVandermonde_ne_zero hα Ka.1
    have hne_sgn : (-1 : ℂ) ^ a.1 ≠ 0 := pow_ne_zero a.1 (by norm_num)
    rw [← hcomp_ord]
    dsimp only [Function.comp_apply]
    rw [hprod_eq, hderiv_log, hvan]
    field_simp [hne_om, hne_v, hne_sgn]

private lemma extMat_one' {q k : ℕ} : extMat k (1 : Matrix (Fin q) (Fin q) ℂ) = 1 := by
  ext J I
  simp only [extMat, Matrix.one_apply]
  by_cases hJI : J = I
  · subst hJI
    rw [if_pos rfl]
    have hsub : (1 : Matrix (Fin q) (Fin q) ℂ).submatrix
        (J.1.orderEmbOfFin J.2) (J.1.orderEmbOfFin J.2) = 1 := by
      ext r s; simp [Matrix.one_apply, (J.1.orderEmbOfFin J.2).injective.eq_iff]
    rw [hsub, Matrix.det_one]
  · rw [if_neg hJI]
    have hne : J.1 ≠ I.1 := fun h => hJI (Subtype.ext h)
    have hex : ∃ x ∈ J.1, x ∉ I.1 := by
      by_contra hall; push_neg at hall
      exact hne (Finset.eq_of_subset_of_card_le hall (by rw [J.2, I.2]))
    obtain ⟨x, hxJ, hxI⟩ := hex
    have hmem : x ∈ Set.range (J.1.orderEmbOfFin J.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hxJ
    obtain ⟨r, rfl⟩ := hmem
    refine Matrix.det_eq_zero_of_row_eq_zero r fun s => ?_
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    exact if_neg fun (heq : J.1.orderEmbOfFin J.2 r = I.1.orderEmbOfFin I.2 s) =>
      hxI (heq ▸ Finset.orderEmbOfFin_mem I.1 I.2 s)

private lemma extMat_mul' {q k : ℕ} (M N : Matrix (Fin q) (Fin q) ℂ) :
    extMat k (M * N) = extMat k M * extMat k N := by
  classical
  ext J I
  simp only [extMat, Matrix.mul_apply]
  let A : Matrix (Fin k) (Fin q) ℂ := M.submatrix (J.1.orderEmbOfFin J.2) id
  let B : Matrix (Fin q) (Fin k) ℂ := N.submatrix id (I.1.orderEmbOfFin I.2)
  have hAB : (M * N).submatrix (J.1.orderEmbOfFin J.2) (I.1.orderEmbOfFin I.2) = A * B := by
    ext r s; simp [A, B, Matrix.mul_apply]
  rw [hAB]
  have hexp : (A * B).det = ∑ f : Fin k → Fin q, (∏ r : Fin k, A r (f r)) * (B.submatrix f id).det := by
    rw [Matrix.det_apply]
    have h1 : ∀ σ : Equiv.Perm (Fin k),
        ∏ r : Fin k, (A * B) (σ r) r =
          ∑ g : Fin k → Fin q, ∏ r : Fin k, A (σ r) (g r) * B (g r) r := by
      intro σ
      simpa [Matrix.mul_apply] using Fintype.prod_sum (fun r c => A (σ r) c * B c r)
    simp_rw [h1, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hre : ∀ f : Fin k → Fin q,
        ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) • (∏ r : Fin k, A (σ r) (f (σ r)) * B (f (σ r)) r) =
          (∏ r : Fin k, A r (f r)) *
            ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) • (∏ r : Fin k, B (f (σ r)) r) := by
      intro f
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hpA : ∏ r : Fin k, A (σ r) (f (σ r)) = ∏ r : Fin k, A r (f r) :=
        Fintype.prod_equiv σ _ _ fun _ => rfl
      rw [Finset.prod_mul_distrib, hpA, zsmul_eq_mul, zsmul_eq_mul]; ring
    have hswap : (∑ g : Fin k → Fin q, ∑ σ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : ℤ) • (∏ r : Fin k, A (σ r) (g r) * B (g r) r))) =
        ∑ f : Fin k → Fin q, ∑ σ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : ℤ) • (∏ r : Fin k, A (σ r) (f (σ r)) * B (f (σ r)) r)) := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      let e : (Fin k → Fin q) ≃ (Fin k → Fin q) :=
        { toFun := fun f r => f (σ r)
          invFun := fun g r => g (σ.symm r)
          left_inv := fun f => by funext r; simp
          right_inv := fun g => by funext r; simp }
      exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    have hsw : (∑ y : Fin k → Fin q, ∑ x : Equiv.Perm (Fin k),
          (Equiv.Perm.sign x • ∏ r : Fin k, A (x r) (y r) * B (y r) r)) =
        ∑ f : Fin k → Fin q, ∑ σ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : ℤ) • (∏ r : Fin k, A (σ r) (f (σ r)) * B (f (σ r)) r)) := hswap
    rw [hsw]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hre f, Matrix.det_apply]; rfl
  rw [hexp]
  have hdrop : ∑ f : Fin k → Fin q, (∏ r : Fin k, A r (f r)) * (B.submatrix f id).det =
      ∑ f ∈ univ.filter (Function.Injective : (Fin k → Fin q) → Prop),
        (∏ r : Fin k, A r (f r)) * (B.submatrix f id).det := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_
    have hni : ¬ Function.Injective f := by simpa using hf
    have ⟨r₁, r₂, hfeq, hne⟩ := Function.not_injective_iff.mp hni
    rw [Matrix.det_zero_of_row_eq hne (by ext s; simp [hfeq]), mul_zero]
  rw [hdrop]
  let eInj : SubFin q k × Equiv.Perm (Fin k) ≃
      {f : Fin k → Fin q // Function.Injective f} :=
    { toFun := fun ⟨K, τ⟩ => ⟨fun r => K.1.orderEmbOfFin K.2 (τ r),
        (K.1.orderEmbOfFin K.2).injective.comp τ.injective⟩
      invFun := fun ⟨f, hf⟩ =>
        let K : SubFin q k := ⟨univ.image f, by
          rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]⟩
        let emb := K.1.orderEmbOfFin K.2
        have hex : ∀ r : Fin k, ∃ s : Fin k, emb s = f r := fun r => by
          have hm : f r ∈ Set.range emb := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem f (mem_univ r)
          exact hm
        let τfun : Fin k → Fin k := fun r => Classical.choose (hex r)
        have hτspec : ∀ r : Fin k, emb (τfun r) = f r := fun r => Classical.choose_spec (hex r)
        have hτinj : Function.Injective τfun := fun r₁ r₂ h =>
          hf (by rw [← hτspec r₁, ← hτspec r₂, h])
        ⟨K, Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτinj)⟩
      left_inv := fun ⟨K, τ⟩ => by
        let f : Fin k → Fin q := fun r => K.1.orderEmbOfFin K.2 (τ r)
        have hf : Function.Injective f := (K.1.orderEmbOfFin K.2).injective.comp τ.injective
        have hKeq : (⟨univ.image f, by
            rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]⟩ :
            SubFin q k) = K := Subtype.ext (by
          ext x; simp only [mem_image, mem_univ, true_and, f]
          constructor
          · rintro ⟨r, rfl⟩; exact Finset.orderEmbOfFin_mem K.1 K.2 (τ r)
          · intro hx
            have hm : x ∈ Set.range (K.1.orderEmbOfFin K.2) := by
              rw [Finset.range_orderEmbOfFin]; exact hx
            obtain ⟨s, rfl⟩ := hm; exact ⟨τ.symm s, by simp⟩)
        refine Prod.ext hKeq ?_
        ext r
        dsimp only
        have h1 : ∀ (K' : SubFin q k) (h : K' = K) (s : Fin k),
            K'.1.orderEmbOfFin K'.2 s = K.1.orderEmbOfFin K.2 s := by
          intro K' h s; subst h; rfl
        have hspec := Classical.choose_spec (show ∃ s : Fin k,
          (univ.image f).orderEmbOfFin (by
            rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]) s = f r from
          by rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact mem_image_of_mem f (mem_univ r))
        have hemb_eq : K.1.orderEmbOfFin K.2
            (Classical.choose (show ∃ s : Fin k,
              (univ.image f).orderEmbOfFin (by
                rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]) s = f r from
              by rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact mem_image_of_mem f (mem_univ r))) =
            K.1.orderEmbOfFin K.2 (τ r) :=
          (h1 ⟨univ.image f, _⟩ hKeq _).symm.trans hspec
        exact congrArg Fin.val ((K.1.orderEmbOfFin K.2).injective hemb_eq)
      right_inv := fun ⟨f, hf⟩ => Subtype.ext (by
        funext r
        exact Classical.choose_spec (show ∃ s : Fin k,
          (univ.image f).orderEmbOfFin (by
            rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]) s = f r from
          by rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact mem_image_of_mem f (mem_univ r))) }
  rw [← Finset.sum_coe_sort (univ.filter (Function.Injective : (Fin k → Fin q) → Prop))]
  let eFilt : {f : Fin k → Fin q // Function.Injective f} ≃
      {f : Fin k → Fin q // f ∈ univ.filter (Function.Injective : (Fin k → Fin q) → Prop)} :=
    Equiv.subtypeEquivRight fun f => by simp
  rw [← Fintype.sum_equiv (eInj.trans eFilt) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hBperm : ∀ τ : Equiv.Perm (Fin k),
      (B.submatrix (fun r => K.1.orderEmbOfFin K.2 (τ r)) id).det =
        (Equiv.Perm.sign τ : ℤ) • (B.submatrix (K.1.orderEmbOfFin K.2) id).det := by
    intro τ
    have hsub : B.submatrix (fun r => K.1.orderEmbOfFin K.2 (τ r)) id =
        (B.submatrix (K.1.orderEmbOfFin K.2) id).submatrix τ id := rfl
    rw [hsub, Matrix.det_permute, zsmul_eq_mul]
  have hdetA : (A.submatrix id (K.1.orderEmbOfFin K.2)).det =
      ∑ τ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : ℤ) • ∏ r : Fin k, A r (K.1.orderEmbOfFin K.2 (τ r)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rfl
  simp only [Equiv.trans_apply, eInj, eFilt, Equiv.coe_fn_mk, Equiv.subtypeEquivRight_apply_coe]
  calc ∑ τ : Equiv.Perm (Fin k),
          (∏ r : Fin k, A r (K.1.orderEmbOfFin K.2 (τ r))) *
            (B.submatrix (fun r => K.1.orderEmbOfFin K.2 (τ r)) id).det
      = (∑ τ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign τ : ℤ) • ∏ r : Fin k, A r (K.1.orderEmbOfFin K.2 (τ r))) *
          (B.submatrix (K.1.orderEmbOfFin K.2) id).det := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [hBperm τ, zsmul_eq_mul, zsmul_eq_mul]; ring
    _ = (A.submatrix id (K.1.orderEmbOfFin K.2)).det * (B.submatrix (K.1.orderEmbOfFin K.2) id).det := by
        rw [← hdetA]

/-- **Theorem 3.12(1b) (Similarity of `T̃_{r, Ω}` to `T_r^{signless}(α)` on distinct roots `α`).** -/
theorem theorem_3_12_similarity {q r : ℕ} (hr : 1 ≤ r) {α : Fin q → ℂ} (hα : Function.Injective α) :
    let Ω := omegaPoly α Finset.univ
    ∃ E_r : (SubFin q r → ℂ) ≃ₗ[ℂ] (SubFin q r → ℂ),
    ∃ E_rp1 : (SubFin q (r + 1) → ℂ) ≃ₗ[ℂ] (SubFin q (r + 1) → ℂ),
      E_rp1.toLinearMap.comp (TtildeMod Ω q r) = (complementOp q r α).mulVecLin.comp E_r.toLinearMap := by
  intro Ω
  have hΩm : Ω.Monic := omegaPoly_monic α Finset.univ
  have hΩd : Ω.natDegree = q := by rw [omegaPoly_natDegree, Finset.card_univ, Fintype.card_fin]
  have hbuild : ∀ k : ℕ, ∃ E : (SubFin q k → ℂ) ≃ₗ[ℂ] (SubFin q k → ℂ),
      E.toLinearMap = (evalExt q k α).comp (extLift q k) := by
    intro k
    let L : (SubFin q k → ℂ) →ₗ[ℂ] (SubFin q k → ℂ) := (evalExt q k α).comp (extLift q k)
    have hinj : Function.Injective L := by
      let V : Matrix (Fin q) (Fin q) ℂ := Matrix.vandermonde α
      have hVdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hα
      have hL_eq : ∀ (v : SubFin q k → ℂ) (K : SubFin q k),
          L v K = (extMat k V).mulVec v K / subsetVandermonde α K.1 := by
        intro v K
        change (evalExt q k α (∑ J : SubFin q k, v J • Finsupp.single (subFinToSubNat J) 1)) K = _
        rw [map_sum, Finset.sum_apply]
        simp only [Matrix.mulVec, dotProduct, extMat, Finset.sum_div]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        simp only [evalExt, LinearMap.coe_mk, AddHom.coe_mk, altPoly_single, one_smul]
        rw [← mul_div_assoc, mul_comm (v J)]
        congr 1; congr 1
        rw [altBasisPoly, RingHom.map_det]
        congr 1
        have hord : ∀ j : Fin k, (J.1.map Fin.valEmbedding).orderEmbOfFin (by rw [Finset.card_map, J.2]) j =
            (J.1.orderEmbOfFin J.2 j).1 := by
          have hsm : StrictMono (fun j : Fin k => (J.1.orderEmbOfFin J.2 j).1) := (J.1.orderEmbOfFin J.2).strictMono
          have hmem : ∀ j : Fin k, (J.1.orderEmbOfFin J.2 j).1 ∈ J.1.map Fin.valEmbedding := fun j =>
            Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem J.1 J.2 j)
          intro j; exact (congrFun (Finset.orderEmbOfFin_unique _ hmem hsm) j).symm
        ext i j; simp [subFinToSubNat, V, Matrix.vandermonde_apply, hord j]
      have hVinv : extMat k V⁻¹ * extMat k V = 1 := by
        rw [← extMat_mul', Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hVdet), extMat_one']
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hmv : (extMat k V).mulVec v = 0 := by
        ext K
        have hK := congrFun hv K
        rw [hL_eq v K, Pi.zero_apply, div_eq_zero_iff] at hK
        exact hK.resolve_right (subsetVandermonde_ne_zero hα K.1)
      calc v = (1 : Matrix (SubFin q k) (SubFin q k) ℂ).mulVec v := by simp
        _ = (extMat k V⁻¹ * extMat k V).mulVec v := by rw [hVinv]
        _ = (extMat k V⁻¹).mulVec ((extMat k V).mulVec v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmv, Matrix.mulVec_zero]
    have hbij : Function.Bijective L := (LinearMap.injective_iff_surjective.mp hinj) |> fun hsurj => ⟨hinj, hsurj⟩
    exact ⟨LinearEquiv.ofBijective L hbij, rfl⟩
  obtain ⟨E_r, hE_r⟩ := hbuild r
  obtain ⟨E_rp1, hE_rp1⟩ := hbuild (r + 1)
  refine ⟨E_r, E_rp1, ?_⟩
  have hfactor : ∀ (k : ℕ) (ω : ExtPoly k),
      evalExt q k α ω = (evalExt q k α) (extLift q k (extProj Ω q k ω)) := by
    intro k ω
    have hbasis : ∀ S : SubNat k,
        evalExt q k α (Finsupp.single S 1) = (evalExt q k α) (extLift q k (extProj Ω q k (Finsupp.single S 1))) := by
      intro S
      have hdeg_mod : ∀ j : Fin k, ((Polynomial.X ^ (S.1.orderEmbOfFin S.2 j) : ℂ[X]) %ₘ Ω).degree < (q : WithBot ℕ) := fun j => by
        rw [← hΩd, ← Polynomial.degree_eq_natDegree hΩm.ne_zero]; exact Polynomial.degree_modByMonic_lt _ hΩm
      ext K
      change evalExt q k α (Finsupp.single S 1) K =
        (evalExt q k α (∑ L : SubFin q k, extProj Ω q k (Finsupp.single S 1) L • Finsupp.single (subFinToSubNat L) 1)) K
      rw [map_sum, Finset.sum_apply]
      have hR_sum : ∑ L : SubFin q k,
            (evalExt q k α (extProj Ω q k (Finsupp.single S 1) L • Finsupp.single (subFinToSubNat L) 1)) K =
          (∑ L : SubFin q k, extProj Ω q k (Finsupp.single S 1) L *
            MvPolynomial.eval (α ∘ K.1.orderEmbOfFin K.2) (altPoly k (Finsupp.single (subFinToSubNat L) 1))) /
            subsetVandermonde α K.1 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        simp only [evalExt, LinearMap.coe_mk, AddHom.coe_mk, mul_div_assoc]
      rw [hR_sum]
      simp only [evalExt, LinearMap.coe_mk, AddHom.coe_mk, altPoly_single, one_smul]
      congr 1
      have hLHS_mat : MvPolynomial.eval (α ∘ K.1.orderEmbOfFin K.2) (altBasisPoly k S) =
          (Matrix.of fun i j : Fin k => (α (K.1.orderEmbOfFin K.2 i)) ^ (S.1.orderEmbOfFin S.2 j)).det := by
        rw [altBasisPoly, RingHom.map_det]; congr 1; ext i j; simp
      rw [hLHS_mat]
      let V : Matrix (Fin q) (Fin q) ℂ := Matrix.vandermonde α
      let A : Matrix (Fin k) (Fin q) ℂ := V.submatrix (K.1.orderEmbOfFin K.2) id
      let B : Matrix (Fin q) (Fin k) ℂ := Matrix.of fun c j => ((Polynomial.X ^ (S.1.orderEmbOfFin S.2 j)) %ₘ Ω).coeff c.1
      have hAB : A * B = Matrix.of fun i j : Fin k => (α (K.1.orderEmbOfFin K.2 i)) ^ (S.1.orderEmbOfFin S.2 j) := by
        ext i j
        simp only [Matrix.mul_apply, A, B, V, Matrix.submatrix_apply, Matrix.vandermonde_apply, id_eq, Matrix.of_apply]
        have hlt : ((Polynomial.X ^ (S.1.orderEmbOfFin S.2 j) : ℂ[X]) %ₘ Ω).degree < (q : WithBot ℕ) := hdeg_mod j
        have heval_sum : ((Polynomial.X ^ (S.1.orderEmbOfFin S.2 j) : ℂ[X]) %ₘ Ω).eval (α (K.1.orderEmbOfFin K.2 i)) =
            ∑ c : Fin q, (α (K.1.orderEmbOfFin K.2 i)) ^ c.1 * ((Polynomial.X ^ (S.1.orderEmbOfFin S.2 j)) %ₘ Ω).coeff c.1 := by
          rw [Polynomial.eval_eq_sum_range' (n := q) (by
            by_cases h0 : (Polynomial.X ^ (S.1.orderEmbOfFin S.2 j) : ℂ[X]) %ₘ Ω = 0
            · rw [h0, Polynomial.natDegree_zero]; exact Fin.pos (K.1.orderEmbOfFin K.2 i)
            · rw [Polynomial.degree_eq_natDegree h0] at hlt; exact_mod_cast hlt)]
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun c _ => mul_comm _ _
        rw [← heval_sum]
        have hroot : Ω.eval (α (K.1.orderEmbOfFin K.2 i)) = 0 := by
          rw [omegaPoly_eval]; exact Finset.prod_eq_zero (Finset.mem_univ _) (sub_self _)
        have hev := congrArg (fun P : ℂ[X] => P.eval (α (K.1.orderEmbOfFin K.2 i)))
          (Polynomial.modByMonic_add_div (Polynomial.X ^ (S.1.orderEmbOfFin S.2 j)) hΩm)
        simp only [Polynomial.eval_add, Polynomial.eval_mul, hroot, zero_mul, add_zero,
          Polynomial.eval_pow, Polynomial.eval_X] at hev
        exact hev
      let M_B : Matrix (Fin q) (Fin q) ℂ := fun c u =>
        if hu : u ∈ K.1 then
          B c (Classical.choose (show ∃ j : Fin k, K.1.orderEmbOfFin K.2 j = u from by
            rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hu))
        else 0
      have hMB_sub : M_B.submatrix id (K.1.orderEmbOfFin K.2) = B := by
        ext c j
        have hj : K.1.orderEmbOfFin K.2 j ∈ K.1 := Finset.orderEmbOfFin_mem K.1 K.2 j
        simp only [Matrix.submatrix_apply, id_eq, M_B, hj, ↓reduceDIte]
        have hspec := Classical.choose_spec (show ∃ j' : Fin k, K.1.orderEmbOfFin K.2 j' = K.1.orderEmbOfFin K.2 j from ⟨j, rfl⟩)
        rw [(K.1.orderEmbOfFin K.2).injective hspec]
      have hCB := congrFun (congrFun (extMat_mul' (k := k) V M_B) K) K
      simp only [extMat, Matrix.mul_apply] at hCB
      have hLHS_cb : (V * M_B).submatrix (K.1.orderEmbOfFin K.2) (K.1.orderEmbOfFin K.2) = A * B := by
        ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, A, id_eq]
        refine Finset.sum_congr rfl fun c _ => by
          have := congrFun (congrFun hMB_sub c) j
          simpa using congrArg (V (K.1.orderEmbOfFin K.2 i) c * ·) this
      rw [← hAB, ← hLHS_cb, hCB]
      refine Finset.sum_congr rfl fun L _ => ?_
      have hL_ord : ∀ j : Fin k, (L.1.map Fin.valEmbedding).orderEmbOfFin (by rw [Finset.card_map, L.2]) j =
          (L.1.orderEmbOfFin L.2 j).1 := by
        have hsm : StrictMono (fun j : Fin k => (L.1.orderEmbOfFin L.2 j).1) := (L.1.orderEmbOfFin L.2).strictMono
        have hmem : ∀ j : Fin k, (L.1.orderEmbOfFin L.2 j).1 ∈ L.1.map Fin.valEmbedding := fun j =>
          Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem L.1 L.2 j)
        intro j; exact (congrFun (Finset.orderEmbOfFin_unique _ hmem hsm) j).symm
      have hV_det : (V.submatrix (K.1.orderEmbOfFin K.2) (L.1.orderEmbOfFin L.2)).det =
          MvPolynomial.eval (α ∘ K.1.orderEmbOfFin K.2) (altBasisPoly k (subFinToSubNat L)) := by
        rw [altBasisPoly, RingHom.map_det]
        congr 1; ext i j; simp [subFinToSubNat, V, Matrix.vandermonde_apply, hL_ord j]
      have hB_det : (M_B.submatrix (L.1.orderEmbOfFin L.2) (K.1.orderEmbOfFin K.2)).det =
          extProj Ω q k (Finsupp.single S 1) L := by
        simp only [extProj, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
          one_smul, extProjBasis]
        congr 1; ext i j
        have := congrFun (congrFun hMB_sub (L.1.orderEmbOfFin L.2 i)) j
        simpa [B] using this
      rw [hV_det, hB_det, mul_comm]
    induction ω using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single S c =>
      rw [show Finsupp.single S c = c • Finsupp.single S (1 : ℂ) by simp, map_smul, map_smul, map_smul, map_smul, ← hbasis S]
  apply LinearMap.ext; intro v; funext M
  simp only [LinearMap.comp_apply, hE_r, hE_rp1, TtildeMod, Matrix.mulVecLin_apply]
  rw [← hfactor (r + 1) (Ttilde r (extLift q r v)), evalExt_Ttilde hr hα (extLift q r v)]

/-- Predicate asserting a multivariate polynomial is symmetric under `S_r`. -/
def isSymPoly (r : ℕ) (f : MvPolynomial (Fin r) ℂ) : Prop :=
  ∀ σ : Equiv.Perm (Fin r), MvPolynomial.rename σ f = f

/-- Predicate asserting a symmetric polynomial `f` lies in `K_r = ker_poly(T_r^{signless})`. -/
def inSymKernel (r : ℕ) (f : MvPolynomial (Fin r) ℂ) : Prop :=
  isSymPoly r f ∧
    ∀ x : Fin (r + 1) → ℂ, Function.Injective x →
      ∑ a : Fin (r + 1), (∑ b ∈ Finset.univ.erase a, (x a - x b)⁻¹) *
        MvPolynomial.eval (x ∘ a.succAbove) f = 0

/-- Universal polynomial kernel `K_r ⊆ ℂ[x_0, ..., x_{r-1}]^{S_r}`. -/
def symKernel (r : ℕ) : Submodule ℂ (MvPolynomial (Fin r) ℂ) where
  carrier := {f | inSymKernel r f}
  zero_mem' := ⟨fun _ => by simp, fun _ _ => by simp⟩
  add_mem' := fun {f g} hf hg =>
    ⟨fun σ => by rw [map_add, hf.1 σ, hg.1 σ],
     fun x hx => by
       simp only [map_add, mul_add, Finset.sum_add_distrib, hf.2 x hx, hg.2 x hx, add_zero]⟩
  smul_mem' := fun c {f} hf =>
    ⟨fun σ => by rw [map_smul, hf.1 σ],
     fun x hx => by
       simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, mul_left_comm, ← Finset.mul_sum, hf.2 x hx, mul_zero]⟩

/-- Vandermonde polynomial `Δ_r(x) = ∏_{i < j} (x_i - x_j)` in `MvPolynomial (Fin r) ℂ`. -/
def vandPolyDec (r : ℕ) : MvPolynomial (Fin r) ℂ :=
  ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r => i < j), (MvPolynomial.X i - MvPolynomial.X j)

lemma vandPolyDec_eval (r : ℕ) (x : Fin r → ℂ) :
    MvPolynomial.eval x (vandPolyDec r) = subsetVandermonde x Finset.univ := by
  simp [vandPolyDec, subsetVandermonde, map_prod]

lemma vandPolyDec_rename (r : ℕ) (σ : Equiv.Perm (Fin r)) :
    MvPolynomial.rename σ (vandPolyDec r) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • vandPolyDec r := by
  -- Evaluate via `Matrix.det_vandermonde`!
  have hv_eq : vandPolyDec r = ((-1 : ℂ) ^ (r * (r - 1) / 2)) •
      (Matrix.of fun i j : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) ℂ) ^ j.1).det := by
    rw [show (Matrix.of fun i j : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) ℂ) ^ j.1) =
        Matrix.vandermonde (fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) ℂ)) from rfl,
        Matrix.det_vandermonde]
    -- Count pairs `i < j` in `Fin r`: `r * (r - 1) / 2`!
    have hcard_pairs : (∑ i : Fin r, (Finset.univ.filter fun j : Fin r => i < j).card) = r * (r - 1) / 2 := by
      have h1 : ∀ i : Fin r, (Finset.univ.filter fun j : Fin r => i < j).card = r - 1 - i.1 := fun i => by
        have himg : Finset.univ.filter (fun j : Fin r => i < j) =
            (Finset.range (r - 1 - i.1)).attach.image (fun t => ⟨i.1 + 1 + t.1, by have := Finset.mem_range.mp t.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.lt_def]
          constructor
          · intro hlt; refine ⟨j.1 - i.1 - 1, by have := j.2; omega, Fin.ext (by dsimp only [Fin.val_mk]; omega)⟩
          · rintro ⟨t, ht, hjeq⟩; rw [← hjeq]; dsimp only [Fin.val_mk]; omega
        rw [himg, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by have := congrArg Fin.val h; dsimp only [Fin.val_mk] at this; omega)),
            Finset.card_attach, Finset.card_range]
      simp_rw [h1]
      rw [Fin.sum_univ_eq_sum_range (fun i => r - 1 - i)]
      have hsum_tri : ∀ m : ℕ, ∑ i ∈ Finset.range m, (m - 1 - i) = m * (m - 1) / 2 := by
        intro m
        induction m with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ']
          have hsum_eq : ∑ x ∈ Finset.range n, (n + 1 - 1 - (x + 1)) = ∑ x ∈ Finset.range n, (n - 1 - x) :=
            Finset.sum_congr rfl fun x _ => by omega
          rw [hsum_eq, ih, show n + 1 - 1 - 0 = n by omega, show n + 1 - 1 = n by omega]
          have h2 : 2 ∣ n * (n - 1) := by
            cases n with | zero => simp | succ k => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k).two_dvd
          obtain ⟨c, hc⟩ := h2
          have h2' : (n + 1) * n = 2 * (c + n) := by
            cases n with | zero => omega | succ k => simp only [Nat.add_sub_cancel] at hc; linarith
          rw [hc, h2', Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
      exact hsum_tri r
    rw [vandPolyDec, ← hcard_pairs, ← Finset.prod_pow_eq_pow_sum]
    have hprod_smul : ∀ (s : Finset (Fin r)) (c : Fin r → ℂ) (g : Fin r → MvPolynomial (Fin r) ℂ),
        (∏ i ∈ s, c i) • (∏ i ∈ s, g i) = ∏ i ∈ s, (c i • g i) := by
      intro s c g
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, Finset.prod_cons, ← ih, smul_mul_smul_comm]
    rw [hprod_smul]
    have hflip : ∀ i : Fin r,
        ((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin r => i < j).card) •
          ∏ j ∈ Finset.univ.filter (fun j : Fin r => i < j), ((MvPolynomial.X j : MvPolynomial (Fin r) ℂ) - MvPolynomial.X i) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin r => i < j), ((MvPolynomial.X i : MvPolynomial (Fin r) ℂ) - MvPolynomial.X j) := by
      intro i
      rw [← Finset.prod_const, hprod_smul]
      refine Finset.prod_congr rfl fun j _ => by simp
    have hprod_Ioi : ∀ i : Fin r, Finset.Ioi i = Finset.univ.filter (fun j : Fin r => i < j) := fun i => by
      ext j; simp
    simp_rw [hprod_Ioi]
    exact Finset.prod_congr rfl fun i _ => (hflip i).symm
  rw [hv_eq, map_smul, smul_comm]
  congr 1
  have hrm : MvPolynomial.rename σ (Matrix.of fun i j : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) ℂ) ^ j.1).det =
      ((Matrix.of fun i j : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) ℂ) ^ j.1).submatrix σ id).det := by
    rw [AlgHom.map_det]
    congr 1; ext i j; simp
  rw [hrm, Matrix.det_permute, Algebra.smul_def, map_intCast]

private lemma mvPoly_eq_zero_of_eval_zero :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℂ), (∀ x : Fin n → ℂ, MvPolynomial.eval x P = 0) → P = 0
  | 0, P, h => by
    have hC : P = MvPolynomial.C (MvPolynomial.eval Fin.elim0 P) := by
      have h0 : ∀ Q : MvPolynomial (Fin 0) ℂ, MvPolynomial.eval Fin.elim0 Q = MvPolynomial.isEmptyRingEquiv ℂ (Fin 0) Q := fun Q => by
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i _ => exact Fin.elim0 i
      rw [h0 P]
      exact ((MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)).symm_apply_apply P).symm
    rw [hC, h Fin.elim0, map_zero]
  | n + 1, P, h => by
    let Q : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n P
    have hQ : Q = 0 := by
      apply Polynomial.ext; intro k
      rw [Polynomial.coeff_zero]
      apply mvPoly_eq_zero_of_eval_zero
      intro y
      have hpoly0 : Q.map (MvPolynomial.eval y) = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ)) (fun a b hab => by dsimp only at hab; exact_mod_cast hab) ?_
        intro m
        rw [Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_map]
        have hev := MvPolynomial.eval_eq_eval_mv_eval' y (m : ℂ) P
        simpa [Q, Polynomial.eval₂_eq_eval_map] using hev.symm.trans (h (Fin.cons (m : ℂ) y))
      have hk := congrArg (fun R : ℂ[X] => R.coeff k) hpoly0
      simpa [Polynomial.coeff_map] using hk
    exact (MvPolynomial.finSuccEquiv ℂ n).injective (by simpa [Q] using hQ)

/-- **Theorem 3.12(1c) (Isomorphism `K_r ≃ ker(T̃_r)` via `f ↦ Δ_r · f`).** -/
theorem theorem_3_12_Kr_iso_ker_Ttilde {r : ℕ} (hr : 1 ≤ r) :
    Nonempty (symKernel r ≃ₗ[ℂ] LinearMap.ker (Ttilde r)) := by
  -- Every alternating polynomial `P ∈ ℂ[x_0, ..., x_{r-1}]` lies in `range (altPoly r)`!
  have halt_range : ∀ P : MvPolynomial (Fin r) ℂ,
      (∀ σ : Equiv.Perm (Fin r), MvPolynomial.rename σ P = ((Equiv.Perm.sign σ : ℤ) : ℂ) • P) →
      ∃ ω : ExtPoly r, altPoly r ω = P := by
    intro P hP
    let mOf : SubNat r → (Fin r →₀ ℕ) := fun S => Finsupp.equivFunOnFinite.symm (fun i => S.1.orderEmbOfFin S.2 i)
    have hmOf_inj : Function.Injective mOf := fun S₁ S₂ h => by
      apply Subtype.ext; ext x
      change x ∈ (S₁.1 : Set ℕ) ↔ x ∈ (S₂.1 : Set ℕ)
      rw [← Finset.range_orderEmbOfFin S₁.1 S₁.2, ← Finset.range_orderEmbOfFin S₂.1 S₂.2]
      have hfun : ∀ i, S₁.1.orderEmbOfFin S₁.2 i = S₂.1.orderEmbOfFin S₂.2 i := fun i => by
        have := congrArg (fun f : Fin r →₀ ℕ => f i) h
        simpa [mOf, Finsupp.equivFunOnFinite_symm_apply_apply] using this
      simp only [Set.mem_range, hfun]
    let suppS : Finset (SubNat r) :=
      P.support.biUnion fun m =>
        if h : Function.Injective (fun i : Fin r => m i) ∧ StrictMono (fun i : Fin r => m i) then
          {⟨Finset.univ.image (fun i => m i), by rw [Finset.card_image_of_injective _ h.1, Finset.card_univ, Fintype.card_fin]⟩}
        else ∅
    let ω : ExtPoly r := ∑ S ∈ suppS, MvPolynomial.coeff (mOf S) P • Finsupp.single S 1
    refine ⟨ω, ?_⟩
    ext m
    by_cases hinj : Function.Injective (fun i : Fin r => m i)
    · let S0 : SubNat r := ⟨Finset.univ.image (fun i => m i),
        by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
      let emb := S0.1.orderEmbOfFin S0.2
      have hmem : ∀ i : Fin r, m i ∈ Set.range emb := fun i => by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem (fun j => m j) (Finset.mem_univ i)
      let σfun : Fin r → Fin r := fun i => Classical.choose (hmem i)
      have hσspec : ∀ i, emb (σfun i) = m i := fun i => Classical.choose_spec (hmem i)
      have hσinj : Function.Injective σfun := fun a b h => hinj (by dsimp only; rw [← hσspec a, ← hσspec b, h])
      let σ : Equiv.Perm (Fin r) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσinj)
      have halt_coeff : ∀ Q : MvPolynomial (Fin r) ℂ,
          (∀ ρ : Equiv.Perm (Fin r), MvPolynomial.rename ρ Q = ((Equiv.Perm.sign ρ : ℤ) : ℂ) • Q) →
          MvPolynomial.coeff m Q = ((Equiv.Perm.sign σ : ℤ) : ℂ) * MvPolynomial.coeff (mOf S0) Q := by
        intro Q hQ
        have hm_map : Finsupp.mapDomain σ.symm (mOf S0) = m := by
          ext i
          rw [Finsupp.mapDomain_equiv_apply]
          simp only [mOf, Finsupp.equivFunOnFinite_symm_apply_apply, Equiv.symm_symm]
          exact hσspec i
        have hc := congrArg (MvPolynomial.coeff m) (hQ σ.symm)
        rw [MvPolynomial.coeff_smul, smul_eq_mul] at hc
        conv_lhs at hc => rw [← hm_map]
        have hsign_symm : Equiv.Perm.sign σ.symm = (Equiv.Perm.sign σ)⁻¹ := map_inv Equiv.Perm.sign σ
        rw [hsign_symm] at hc
        have hcr : MvPolynomial.coeff (Finsupp.mapDomain σ.symm (mOf S0)) (MvPolynomial.rename σ.symm Q) =
            MvPolynomial.coeff (mOf S0) Q := by
          rw [MvPolynomial.coeff_rename_mapDomain _ σ.symm.injective]
        rw [hcr] at hc
        have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        have hinv : (((Equiv.Perm.sign σ)⁻¹ : ℤˣ) : ℂ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hinv] at hc
        calc MvPolynomial.coeff m Q
            = ((Equiv.Perm.sign σ : ℤ) : ℂ) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * MvPolynomial.coeff m Q) := by
              rw [← mul_assoc, hsq, one_mul]
          _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * MvPolynomial.coeff (mOf S0) Q := by rw [← hc]
      have halt_altPoly : ∀ ρ : Equiv.Perm (Fin r),
          MvPolynomial.rename ρ (altPoly r ω) = ((Equiv.Perm.sign ρ : ℤ) : ℂ) • altPoly r ω := by
        intro ρ
        induction ω using Finsupp.induction_linear with
        | zero => simp
        | add u v hu hv => rw [map_add, map_add, hu, hv, smul_add]
        | single S c =>
          rw [altPoly_single, map_smul, smul_comm]
          congr 1
          simp only [altBasisPoly]
          have hrm : MvPolynomial.rename ρ (Matrix.of fun i j : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) ℂ) ^ (S.1.orderEmbOfFin S.2 j)).det =
              ((Matrix.of fun i j : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) ℂ) ^ (S.1.orderEmbOfFin S.2 j)).submatrix ρ id).det := by
            rw [AlgHom.map_det]; congr 1; ext i j; simp
          rw [hrm, Matrix.det_permute, Algebra.smul_def, map_intCast]
      rw [halt_coeff (altPoly r ω) halt_altPoly, halt_coeff P hP]
      congr 1
      simp only [ω, map_sum, map_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
        altPoly_single, one_smul]
      have hbasis_c : ∀ S : SubNat r, MvPolynomial.coeff (mOf S0) (altBasisPoly r S) = if S = S0 then 1 else 0 := by
        intro S
        simp only [altBasisPoly, Matrix.det_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
          zsmul_eq_mul, Matrix.of_apply]
        have hpc : ∀ τ : Equiv.Perm (Fin r),
            MvPolynomial.coeff (mOf S0) (∏ j : Fin r, (MvPolynomial.X (τ j) : MvPolynomial (Fin r) ℂ) ^ (S.1.orderEmbOfFin S.2 j)) =
            if τ = 1 ∧ S = S0 then 1 else 0 := by
          intro τ
          have hmon : (∏ j : Fin r, (MvPolynomial.X (τ j) : MvPolynomial (Fin r) ℂ) ^ (S.1.orderEmbOfFin S.2 j)) =
              MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => S.1.orderEmbOfFin S.2 (τ.symm i))) (1 : ℂ) := by
            have h1 : ∀ j : Fin r, (MvPolynomial.X (τ j) : MvPolynomial (Fin r) ℂ) ^ (S.1.orderEmbOfFin S.2 j) =
                MvPolynomial.monomial (Finsupp.single (τ j) (S.1.orderEmbOfFin S.2 j)) (1 : ℂ) := fun j => by
              rw [MvPolynomial.X_pow_eq_monomial]
            simp_rw [h1]
            have hgen : ∀ (s : Finset (Fin r)) (f : Fin r → Fin r →₀ ℕ),
                ∏ j ∈ s, MvPolynomial.monomial (f j) (1 : ℂ) = MvPolynomial.monomial (∑ j ∈ s, f j) (1 : ℂ) := by
              intro s f; induction s using Finset.cons_induction with
              | empty => simp
              | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.monomial_mul, one_mul]
            rw [hgen]
            refine congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) (Finsupp.ext fun i => ?_)
            simp only [Finsupp.finset_sum_apply, Finsupp.single_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
            rw [Finset.sum_eq_single (τ.symm i) (fun j _ hne => if_neg (fun h => hne (by rw [← h, Equiv.symm_apply_apply])))
              (fun h => absurd (Finset.mem_univ _) h)]; simp
          rw [hmon, MvPolynomial.coeff_monomial]
          have hiff : Finsupp.equivFunOnFinite.symm (fun i => S.1.orderEmbOfFin S.2 (τ.symm i)) = mOf S0 ↔ τ = 1 ∧ S = S0 := by
            constructor
            · intro heq
              have hfun : ∀ i, S.1.orderEmbOfFin S.2 (τ.symm i) = S0.1.orderEmbOfFin S0.2 i := fun i => by
                have := congrArg (fun f : Fin r →₀ ℕ => f i) heq
                simpa [mOf, Finsupp.equivFunOnFinite_symm_apply_apply] using this
              have hτ_sm : StrictMono τ.symm := fun a b hab =>
                (S.1.orderEmbOfFin S.2).lt_iff_lt.mp (by rw [hfun a, hfun b]; exact (S0.1.orderEmbOfFin S0.2).strictMono hab)
              have hτ_eq : τ.symm = 1 := by
                have he := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin r)))
                  (by rw [Finset.card_univ, Fintype.card_fin]) (fun _ => Finset.mem_univ _) hτ_sm
                have hid := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin r)))
                  (by rw [Finset.card_univ, Fintype.card_fin]) (fun _ => Finset.mem_univ _) strictMono_id
                ext i; exact congrArg Fin.val (congrFun (he.trans hid.symm) i)
              have hτ1 : τ = 1 := by rw [← Equiv.symm_symm τ, hτ_eq]; rfl
              refine ⟨hτ1, Subtype.ext ?_⟩
              ext x
              change x ∈ (S.1 : Set ℕ) ↔ x ∈ (S0.1 : Set ℕ)
              rw [← Finset.range_orderEmbOfFin S.1 S.2, ← Finset.range_orderEmbOfFin S0.1 S0.2]
              simp only [Set.mem_range]
              have hfun' : ∀ j, S.1.orderEmbOfFin S.2 j = S0.1.orderEmbOfFin S0.2 j := fun j => by
                simpa [hτ_eq] using hfun j
              exact ⟨fun ⟨j, hj⟩ => ⟨j, (hfun' j).symm.trans hj⟩,
                     fun ⟨j, hj⟩ => ⟨j, (hfun' j).trans hj⟩⟩
            · rintro ⟨rfl, rfl⟩; rfl
          by_cases h : τ = 1 ∧ S = S0
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (mt hiff.mp h), if_neg h]
        simp_rw [hpc]
        by_cases hS : S = S0
        · subst hS; rw [if_pos rfl, Finset.sum_eq_single (1 : Equiv.Perm (Fin r)) (fun τ _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]; simp
        · rw [if_neg hS]; exact Finset.sum_eq_zero fun τ _ => by simp [hS]
      simp_rw [hbasis_c]
      by_cases hS0 : S0 ∈ suppS
      · rw [Finset.sum_eq_single S0 (fun S _ hne => by simp [hne]) (fun h => absurd hS0 h), if_pos rfl, mul_one]
      · rw [Finset.sum_eq_zero (fun S hS => by simp [show S ≠ S0 from fun h => hS0 (h ▸ hS)])]
        symm
        by_contra hne0
        apply hS0
        refine Finset.mem_biUnion.mpr ⟨mOf S0, MvPolynomial.mem_support_iff.mpr hne0, ?_⟩
        have hsm : StrictMono (fun i : Fin r => mOf S0 i) := by
          simpa [mOf] using (S0.1.orderEmbOfFin S0.2).strictMono
        rw [dif_pos ⟨hsm.injective, hsm⟩, Finset.mem_singleton]
        apply Subtype.ext; ext x
        simp only [mOf, Finsupp.equivFunOnFinite_symm_apply_apply, Finset.mem_image, Finset.mem_univ, true_and]
        change x ∈ (S0.1 : Set ℕ) ↔ ∃ a : Fin r, (S0.1.orderEmbOfFin S0.2) a = x
        rw [← Finset.range_orderEmbOfFin S0.1 S0.2]; rfl
    · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
      have hkill : ∀ Q : MvPolynomial (Fin r) ℂ,
          (∀ ρ : Equiv.Perm (Fin r), MvPolynomial.rename ρ Q = ((Equiv.Perm.sign ρ : ℤ) : ℂ) • Q) →
          MvPolynomial.coeff m Q = 0 := by
        intro Q hQ
        have hm_fix : Finsupp.mapDomain (Equiv.swap i j) m = m := by
          ext t
          rw [Finsupp.mapDomain_equiv_apply]
          by_cases hti : t = i
          · subst hti; simp [hij]
          · by_cases htj : t = j
            · subst htj; simp [hij]
            · simp [Equiv.swap_apply_of_ne_of_ne hti htj]
        have hc := congrArg (MvPolynomial.coeff m) (hQ (Equiv.swap i j))
        rw [MvPolynomial.coeff_smul, smul_eq_mul, Equiv.Perm.sign_swap hne] at hc
        have hcr : MvPolynomial.coeff m (MvPolynomial.rename (Equiv.swap i j) Q) = MvPolynomial.coeff m Q := by
          conv_lhs => rw [← hm_fix]
          exact MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap i j).injective Q m
        rw [hcr] at hc
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hc
        have : (2 : ℂ) * MvPolynomial.coeff m Q = 0 := by linear_combination hc
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have halt_altPoly : ∀ ρ : Equiv.Perm (Fin r),
          MvPolynomial.rename ρ (altPoly r ω) = ((Equiv.Perm.sign ρ : ℤ) : ℂ) • altPoly r ω := by
        intro ρ
        induction ω using Finsupp.induction_linear with
        | zero => simp
        | add u v hu hv => rw [map_add, map_add, hu, hv, smul_add]
        | single S c =>
          rw [altPoly_single, map_smul, smul_comm]; congr 1; simp only [altBasisPoly]
          have hrm : MvPolynomial.rename ρ (Matrix.of fun a b : Fin r => (MvPolynomial.X a : MvPolynomial (Fin r) ℂ) ^ (S.1.orderEmbOfFin S.2 b)).det =
              ((Matrix.of fun a b : Fin r => (MvPolynomial.X a : MvPolynomial (Fin r) ℂ) ^ (S.1.orderEmbOfFin S.2 b)).submatrix ρ id).det := by
            rw [AlgHom.map_det]; congr 1; ext a b; simp
          rw [hrm, Matrix.det_permute, Algebra.smul_def, map_intCast]
      rw [hkill (altPoly r ω) halt_altPoly, hkill P hP]
  -- Conversely, every `altPoly r ω` is divisible by `vandPolyDec r` with a symmetric quotient `f`!
  -- Prove divisibility via `MvPolynomial.X i - MvPolynomial.X j ∣ altBasisPoly r S` (or direct division in `ℂ[x_0, ..., x_{r-1}]`)!
  have hdvd_vand : ∀ (ω : ExtPoly r), ∃ f : MvPolynomial (Fin r) ℂ, isSymPoly r f ∧ altPoly r ω = vandPolyDec r * f := by
    have hdvd_all : ∀ (S : Finset (Fin r × Fin r)), (∀ p ∈ S, p.1 < p.2) →
        ∀ P : MvPolynomial (Fin r) ℂ,
          (∀ ρ : Equiv.Perm (Fin r), MvPolynomial.rename ρ P = ((Equiv.Perm.sign ρ : ℤ) : ℂ) • P) →
          (∏ p ∈ S, (MvPolynomial.X p.1 - MvPolynomial.X p.2)) ∣ P := by
      intro S
      induction S using Finset.cons_induction with
      | empty => intro _ _ _; simp
      | cons a S ha ih =>
        intro hlt P hP
        have ha_lt : a.1 < a.2 := hlt a (Finset.mem_cons_self a S)
        obtain ⟨Q, hQ⟩ := ih (fun p hp => hlt p (Finset.mem_cons_of_mem hp)) P hP
        let e : Option {k : Fin r // k ≠ a.1} ≃ Fin r :=
          { toFun := fun o => match o with | none => a.1 | some ⟨k, _⟩ => k
            invFun := fun k => if h : k = a.1 then none else some ⟨k, h⟩
            left_inv := fun o => by cases o with | none => simp | some k => simp [k.2]
            right_inv := fun k => by by_cases h : k = a.1 <;> simp [h] }
        let equivPoly : MvPolynomial (Fin r) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial {k : Fin r // k ≠ a.1} ℂ) :=
          (MvPolynomial.renameEquiv ℂ e.symm).trans (MvPolynomial.optionEquivLeft ℂ {k : Fin r // k ≠ a.1})
        let a2' : {k : Fin r // k ≠ a.1} := ⟨a.2, (ne_of_lt ha_lt).symm⟩
        let ev : MvPolynomial (Fin r) ℂ →+* MvPolynomial {k : Fin r // k ≠ a.1} ℂ :=
          (Polynomial.evalRingHom (MvPolynomial.X a2')).comp equivPoly.toRingHom
        have hev_X : ∀ k : Fin r, ev (MvPolynomial.X k) = MvPolynomial.X (if hk : k = a.1 then a2' else ⟨k, hk⟩) := fun k => by
          change Polynomial.eval (MvPolynomial.X a2') (equivPoly (MvPolynomial.X k)) = _
          simp only [equivPoly, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
          by_cases hk : k = a.1
          · subst hk
            simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte, MvPolynomial.optionEquivLeft_X_none, Polynomial.eval_X]
          · simp only [e, Equiv.coe_fn_symm_mk, hk, ↓reduceDIte, MvPolynomial.optionEquivLeft_X_some, Polynomial.eval_C]
        have hev_C : ∀ c : ℂ, ev (MvPolynomial.C c) = MvPolynomial.C c := fun c => by
          change Polynomial.eval (MvPolynomial.X a2') (equivPoly (MvPolynomial.C c)) = _
          simp only [equivPoly, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
            MvPolynomial.optionEquivLeft_C, Polynomial.eval_C]
        have hev_P : ev P = 0 := by
          have hanti : MvPolynomial.rename (Equiv.swap a.1 a.2) P = -P := by
            rw [hP, Equiv.Perm.sign_swap (ne_of_lt ha_lt)]; simp
          have hev_sw : ev.comp (MvPolynomial.rename (Equiv.swap a.1 a.2)).toRingHom = ev := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [hev_C]
            · intro k
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X]
              rw [hev_X, hev_X]
              by_cases h1 : k = a.1
              · subst h1; simp [Equiv.swap_apply_left, (ne_of_lt ha_lt).symm, a2']
              · by_cases h2 : k = a.2
                · subst h2; simp [Equiv.swap_apply_right, (ne_of_lt ha_lt).symm, a2']
                · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1]
          have h0 := congrArg ev hanti
          have h1 : ev (MvPolynomial.rename (Equiv.swap a.1 a.2) P) = ev P := RingHom.congr_fun hev_sw P
          rw [h1, map_neg] at h0
          have h2 : (2 : ℂ) • ev P = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h0
          exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
        have hev_prod_ne : ev (∏ p ∈ S, (MvPolynomial.X p.1 - MvPolynomial.X p.2)) ≠ 0 := by
          rw [map_prod]
          refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
          have hp_lt : p.1 < p.2 := hlt p (Finset.mem_cons_of_mem hp)
          have hp_ne_a : p ≠ a := fun h => ha (h ▸ hp)
          rw [map_sub, hev_X, hev_X]
          intro hzero
          have hidx : (if hk : p.1 = a.1 then a2' else ⟨p.1, hk⟩) = (if hk : p.2 = a.1 then a2' else ⟨p.2, hk⟩) := by
            have hc := congrArg (MvPolynomial.coeff (Finsupp.single (if hk : p.1 = a.1 then a2' else ⟨p.1, hk⟩) 1)) (sub_eq_zero.mp hzero)
            simp only [MvPolynomial.coeff_X', ↓reduceIte] at hc
            by_contra hne_u
            rw [if_neg (fun h => hne_u ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h).symm)] at hc
            exact one_ne_zero hc
          split_ifs at hidx with h1 h2 h2
          · exact absurd (h1.trans h2.symm) (ne_of_lt hp_lt)
          · exact hp_ne_a (Prod.ext h1 (congrArg Subtype.val hidx.symm))
          · have h21 : p.1 = a.2 := congrArg Subtype.val hidx
            have hlt1 : p.1.1 < p.2.1 := hp_lt
            have hlt2 : a.1.1 < a.2.1 := ha_lt
            have heq1 : p.2.1 = a.1.1 := congrArg Fin.val h2
            have heq2 : p.1.1 = a.2.1 := congrArg Fin.val h21
            omega
          · exact absurd (congrArg Subtype.val hidx) (ne_of_lt hp_lt)
        have hev_Q : Polynomial.IsRoot (equivPoly Q) (MvPolynomial.X a2') := by
          change ev Q = 0
          rw [hQ, map_mul] at hev_P
          exact (mul_eq_zero.mp hev_P).resolve_left hev_prod_ne
        obtain ⟨R0, hR0⟩ := Polynomial.dvd_iff_isRoot.mpr hev_Q
        have hlin : equivPoly (MvPolynomial.X a.1 - MvPolynomial.X a.2) = Polynomial.X - Polynomial.C (MvPolynomial.X a2') := by
          simp only [equivPoly, AlgEquiv.trans_apply, map_sub, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
            e, Equiv.coe_fn_symm_mk, ↓reduceDIte, (ne_of_lt ha_lt).symm,
            MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some, a2']
        have hQdvd : (MvPolynomial.X a.1 - MvPolynomial.X a.2) ∣ Q := ⟨equivPoly.symm R0, equivPoly.injective (by
          rw [map_mul, hlin, AlgEquiv.apply_symm_apply, hR0])⟩
        obtain ⟨R1, hR1⟩ := hQdvd
        refine ⟨R1, ?_⟩
        rw [Finset.prod_cons, hQ, hR1]; ring
    intro ω
    have halt_ω : ∀ ρ : Equiv.Perm (Fin r),
        MvPolynomial.rename ρ (altPoly r ω) = ((Equiv.Perm.sign ρ : ℤ) : ℂ) • altPoly r ω := by
      intro ρ
      induction ω using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => rw [map_add, map_add, hu, hv, smul_add]
      | single S c =>
        rw [altPoly_single, map_smul, smul_comm]; congr 1; simp only [altBasisPoly]
        have hrm : MvPolynomial.rename ρ (Matrix.of fun a b : Fin r => (MvPolynomial.X a : MvPolynomial (Fin r) ℂ) ^ (S.1.orderEmbOfFin S.2 b)).det =
            ((Matrix.of fun a b : Fin r => (MvPolynomial.X a : MvPolynomial (Fin r) ℂ) ^ (S.1.orderEmbOfFin S.2 b)).submatrix ρ id).det := by
          rw [AlgHom.map_det]; congr 1; ext a b; simp
        rw [hrm, Matrix.det_permute, Algebra.smul_def, map_intCast]
    let pairs : Finset (Fin r × Fin r) := (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 < p.2
    have hv_eq : vandPolyDec r = ∏ p ∈ pairs, (MvPolynomial.X p.1 - MvPolynomial.X p.2) := by
      rw [vandPolyDec, Finset.prod_sigma' Finset.univ (fun i : Fin r => Finset.univ.filter (fun j : Fin r => i < j))
        (fun i j => MvPolynomial.X i - MvPolynomial.X j)]
      refine Finset.prod_bij (fun p _ => (p.1, p.2))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩)
        (fun a _ b _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
        (fun p hp => ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, rfl⟩)
        (fun _ _ => rfl)
    obtain ⟨f, hf⟩ := hdvd_all pairs (fun p hp => (Finset.mem_filter.mp hp).2) (altPoly r ω) halt_ω
    rw [← hv_eq] at hf
    have hv_ne : vandPolyDec r ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (fun i : Fin r => (i.1 : ℂ))) h0
      rw [vandPolyDec_eval, map_zero] at hev
      exact subsetVandermonde_ne_zero (fun a b h => Fin.ext (by exact_mod_cast h)) Finset.univ hev
    refine ⟨f, fun σ => ?_, hf⟩
    have h1 := halt_ω σ
    rw [hf, map_mul, vandPolyDec_rename] at h1
    have h2 : vandPolyDec r * MvPolynomial.rename σ f = vandPolyDec r * f := by
      have hs : ((Equiv.Perm.sign σ : ℤ) : ℂ) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have h3 : ((Equiv.Perm.sign σ : ℤ) : ℂ) • (vandPolyDec r * MvPolynomial.rename σ f) =
          ((Equiv.Perm.sign σ : ℤ) : ℂ) • (vandPolyDec r * f) := by
        simpa [smul_mul_assoc] using h1
      exact smul_right_injective _ hs h3
    exact mul_left_cancel₀ hv_ne h2
  -- Now construct the explicit linear equivalence `symKernel r ≃ₗ[ℂ] LinearMap.ker (Ttilde r)`!
  have hvan_step : ∀ (x : Fin (r + 1) → ℂ) (a : Fin (r + 1)),
      subsetVandermonde x Finset.univ =
        (-1 : ℂ) ^ a.1 * (∏ b ∈ Finset.univ.erase a, (x a - x b)) *
          subsetVandermonde (x ∘ a.succAbove) Finset.univ := by
    intro x a
    have hins : (Finset.univ : Finset (Fin (r + 1))) = insert a (Finset.univ.erase a) :=
      (Finset.insert_erase (Finset.mem_univ a)).symm
    conv_lhs => rw [hins]
    rw [subsetVandermonde_insert x (Finset.univ.erase a) (Finset.notMem_erase a _), omegaPoly_eval]
    have hcard_lt : ((Finset.univ.erase a).filter fun c => c < a).card = a.1 := by
      have hf : (Finset.univ.erase a).filter (fun c => c < a) = Finset.univ.filter (fun c => c < a) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun hlt => ⟨ne_of_lt hlt, hlt⟩⟩
      rw [hf]
      have hfin : (Finset.univ.filter fun c : Fin (r + 1) => c < a) = (Finset.range a.1).attach.image
          (fun t => ⟨t.1, lt_trans (Finset.mem_range.mp t.2) a.2⟩) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hc => ⟨c.1, hc, Fin.ext rfl⟩, fun ⟨t, ht, hct⟩ => hct ▸ ht⟩
      rw [hfin, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hsub_v : subsetVandermonde x (Finset.univ.erase a) = subsetVandermonde (x ∘ a.succAbove) Finset.univ := by
      unfold subsetVandermonde
      symm
      refine Finset.prod_bij (fun i _ => a.succAbove i)
        (fun i _ => Finset.mem_erase.mpr ⟨Fin.succAbove_ne a i, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Fin.succAbove_right_injective h)
        (fun c hc => by obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hc); exact ⟨i, Finset.mem_univ i, rfl⟩)
        (fun i _ => ?_)
      refine Finset.prod_bij (fun j _ => a.succAbove j)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Fin.succAbove_ne a j, Finset.mem_univ _⟩,
          (Fin.strictMono_succAbove a) (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => Fin.succAbove_right_injective h)
        (fun d hd => by
          have ⟨hde, hlt⟩ := Finset.mem_filter.mp hd
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hde)
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Fin.strictMono_succAbove a).lt_iff_lt.mp hlt⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hcard_lt, hsub_v]
  have hTtilde_iff : ∀ (ω : ExtPoly r) (f : MvPolynomial (Fin r) ℂ),
      altPoly r ω = vandPolyDec r * f →
      (Ttilde r ω = 0 ↔ ∀ x : Fin (r + 1) → ℂ, Function.Injective x →
        ∑ a : Fin (r + 1), (∑ b ∈ Finset.univ.erase a, (x a - x b)⁻¹) * MvPolynomial.eval (x ∘ a.succAbove) f = 0) := by
    intro ω f hωf
    have heval_rel : ∀ (x : Fin (r + 1) → ℂ), Function.Injective x →
        MvPolynomial.eval x (altPoly (r + 1) (Ttilde r ω)) =
          subsetVandermonde x Finset.univ *
            ∑ a : Fin (r + 1), (∑ b ∈ Finset.univ.erase a, (x a - x b)⁻¹) * MvPolynomial.eval (x ∘ a.succAbove) f := by
      intro x hx
      rw [altPoly_Ttilde_eval hr ω x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hderiv_log : (Polynomial.derivative (∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (x b)))).eval (x a) =
          (∏ b ∈ Finset.univ.erase a, (x a - x b)) * ∑ b ∈ Finset.univ.erase a, (x a - x b)⁻¹ := by
        have hgen : ∀ (S : Finset (Fin (r + 1))), (∀ b ∈ S, x a ≠ x b) →
            (Polynomial.derivative (∏ b ∈ S, (Polynomial.X - Polynomial.C (x b)))).eval (x a) =
              (∏ b ∈ S, (x a - x b)) * ∑ b ∈ S, (x a - x b)⁻¹ := by
          intro S
          induction S using Finset.cons_induction with
          | empty => intro _; simp
          | cons u S hu ih =>
            intro hne
            have hne_u : x a - x u ≠ 0 := sub_ne_zero.mpr (hne u (Finset.mem_cons_self u S))
            rw [Finset.prod_cons, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
                Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
                Polynomial.eval_prod, ih (fun b hb => hne b (Finset.mem_cons_of_mem hb)),
                Finset.prod_cons, Finset.sum_cons]
            have hev_p : ∏ b ∈ S, (Polynomial.X - Polynomial.C (x b)).eval (x a) = ∏ b ∈ S, (x a - x b) := by
              refine Finset.prod_congr rfl fun b _ => by simp
            rw [hev_p]
            have hinv : (x a - x u) * (x a - x u)⁻¹ = 1 := mul_inv_cancel₀ hne_u
            linear_combination -(∏ b ∈ S, (x a - x b)) * hinv
        exact hgen (Finset.univ.erase a) fun b hb => hx.ne (Finset.ne_of_mem_erase hb).symm
      have hev_ω : MvPolynomial.eval (x ∘ a.succAbove) (altPoly r ω) =
          subsetVandermonde (x ∘ a.succAbove) Finset.univ * MvPolynomial.eval (x ∘ a.succAbove) f := by
        rw [hωf, map_mul, vandPolyDec_eval]
      rw [hderiv_log, hev_ω, hvan_step x a]; ring
    constructor
    · intro h0 x hx
      have h1 := heval_rel x hx
      rw [h0, map_zero, map_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (subsetVandermonde_ne_zero hx Finset.univ)
    · intro hall
      apply altPoly_injective (r + 1)
      rw [map_zero]
      have hall_x : ∀ x : Fin (r + 1) → ℂ, MvPolynomial.eval x (vandPolyDec (r + 1) * altPoly (r + 1) (Ttilde r ω)) = 0 := by
        intro x
        rw [map_mul, vandPolyDec_eval]
        by_cases hx : Function.Injective x
        · rw [heval_rel x hx, hall x hx, mul_zero, mul_zero]
        · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hx
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h0 : subsetVandermonde x Finset.univ = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i)
                (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩) (sub_eq_zero.mpr hij))
            rw [h0, zero_mul]
          · have h0 : subsetVandermonde x Finset.univ = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j)
                (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩) (sub_eq_zero.mpr hij.symm))
            rw [h0, zero_mul]
      have hmul0 : vandPolyDec (r + 1) * altPoly (r + 1) (Ttilde r ω) = 0 :=
        mvPoly_eq_zero_of_eval_zero _ hall_x
      have hv_ne : vandPolyDec (r + 1) ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval (fun i : Fin (r + 1) => (i.1 : ℂ))) h0
        rw [vandPolyDec_eval, map_zero] at hev
        exact subsetVandermonde_ne_zero (fun a b h => Fin.ext (by exact_mod_cast h)) Finset.univ hev
      exact (mul_eq_zero.mp hmul0).resolve_left hv_ne
  -- Assemble the `LinearEquiv` `Φ : symKernel r ≃ₗ[ℂ] LinearMap.ker (Ttilde r)`!
  have hex_to : ∀ f : symKernel r, ∃ ω : LinearMap.ker (Ttilde r), altPoly r ω.1 = vandPolyDec r * f.1 := fun f => by
    have halt_f : ∀ σ : Equiv.Perm (Fin r), MvPolynomial.rename σ (vandPolyDec r * f.1) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • (vandPolyDec r * f.1) := fun σ => by
      rw [map_mul, vandPolyDec_rename, f.2.1 σ, smul_mul_assoc]
    obtain ⟨ω, hω⟩ := halt_range (vandPolyDec r * f.1) halt_f
    exact ⟨⟨ω, (hTtilde_iff ω f.1 hω).mpr f.2.2⟩, hω⟩
  let toFun : symKernel r → LinearMap.ker (Ttilde r) := fun f => (hex_to f).choose
  have hto_spec : ∀ f : symKernel r, altPoly r (toFun f).1 = vandPolyDec r * f.1 := fun f => (hex_to f).choose_spec
  let Φ : symKernel r →ₗ[ℂ] LinearMap.ker (Ttilde r) :=
    { toFun := toFun
      map_add' := fun f g => Subtype.ext (altPoly_injective r (by
        rw [Submodule.coe_add, map_add, hto_spec, hto_spec, hto_spec, Submodule.coe_add, mul_add]))
      map_smul' := fun c f => Subtype.ext (altPoly_injective r (by
        simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, map_smul, hto_spec, mul_smul_comm])) }
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro f g hEq
      have h1 : vandPolyDec r * f.1 = vandPolyDec r * g.1 := by
        rw [← hto_spec f, ← hto_spec g]
        exact congrArg (fun z : LinearMap.ker (Ttilde r) => altPoly r z.1) hEq
      have hv_ne : vandPolyDec r ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval (fun i : Fin r => (i.1 : ℂ))) h0
        rw [vandPolyDec_eval, map_zero] at hev
        exact subsetVandermonde_ne_zero (fun a b h => Fin.ext (by exact_mod_cast h)) Finset.univ hev
      exact Subtype.ext (mul_left_cancel₀ hv_ne h1)
    · intro ω
      obtain ⟨f, hfsym, hfω⟩ := hdvd_vand ω.1
      have hfker : inSymKernel r f := ⟨hfsym, (hTtilde_iff ω.1 f hfω).mp ω.2⟩
      refine ⟨⟨f, hfker⟩, Subtype.ext (altPoly_injective r ?_)⟩
      change altPoly r (toFun ⟨f, hfker⟩).1 = altPoly r ω.1
      rw [hto_spec ⟨f, hfker⟩, ← hfω]
  exact ⟨LinearEquiv.ofBijective Φ hΦ_bij⟩

/-- Shuffle product `(f * g)(x_0, ..., x_{r+s-1}) = ∑_{|A|=r} f(x_A) g(x_{Aᶜ})`. -/
def shuffleProd {r s : ℕ} (f : MvPolynomial (Fin r) ℂ) (g : MvPolynomial (Fin s) ℂ) :
    MvPolynomial (Fin (r + s)) ℂ :=
  ∑ A : SubFin (r + s) r,
    MvPolynomial.rename (A.1.orderEmbOfFin A.2) f *
      MvPolynomial.rename (A.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, A.2]; omega)) g

/-- Symmetric-polynomial action `(T_r^{signless} f)(x)` evaluated at an `(r + 1)`-tuple `x`. -/
def TsignlessEval {r : ℕ} (f : MvPolynomial (Fin r) ℂ) (x : Fin (r + 1) → ℂ) : ℂ :=
  ∑ a : Fin (r + 1), (∑ b ∈ Finset.univ.erase a, (x a - x b)⁻¹) * MvPolynomial.eval (x ∘ a.succAbove) f

/-- **Theorem 3.12(2a) (`T^{signless}` is a derivation of the shuffle product on symmetric polynomials).** -/
theorem theorem_3_12_shuffle_derivation {r s : ℕ}
    {f : MvPolynomial (Fin r) ℂ} (hf : isSymPoly r f)
    {g : MvPolynomial (Fin s) ℂ} (hg : isSymPoly s g)
    (x : Fin (r + s + 1) → ℂ) :
    TsignlessEval (shuffleProd f g) x =
      (∑ B : SubFin (r + s + 1) (r + 1),
        TsignlessEval f (x ∘ B.1.orderEmbOfFin B.2) *
          MvPolynomial.eval (x ∘ B.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, B.2]; omega)) g) +
      (∑ A : SubFin (r + s + 1) r,
        MvPolynomial.eval (x ∘ A.1.orderEmbOfFin A.2) f *
          TsignlessEval g (x ∘ A.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, A.2]; omega))) := by
  unfold TsignlessEval shuffleProd
  simp_rw [map_sum, map_mul, MvPolynomial.eval_rename, Finset.mul_sum]
  have hsplit_term : ∀ (a : Fin (r + s + 1)) (K : SubFin (r + s) r),
      (∑ b ∈ Finset.univ.erase a, (x a - x b)⁻¹) =
        (∑ b ∈ K.1.map (Fin.succAboveOrderEmb a).toEmbedding, (x a - x b)⁻¹) +
        (∑ b ∈ K.1ᶜ.map (Fin.succAboveOrderEmb a).toEmbedding, (x a - x b)⁻¹) := by
    intro a K
    let K' : Finset (Fin (r + s + 1)) := K.1.map (Fin.succAboveOrderEmb a).toEmbedding
    let L' : Finset (Fin (r + s + 1)) := K.1ᶜ.map (Fin.succAboveOrderEmb a).toEmbedding
    have hun : Finset.univ.erase a = K' ∪ L' := by
      ext b; simp only [K', L', Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_map, Finset.mem_compl, RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
      constructor
      · intro hne
        obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hne
        by_cases hu : u ∈ K.1 <;> [exact Or.inl ⟨u, hu, rfl⟩; exact Or.inr ⟨u, hu, rfl⟩]
      · rintro (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩) <;> exact Fin.succAbove_ne a u
    have hdisj : Disjoint K' L' := Finset.disjoint_left.mpr fun b h1 h2 => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h2
      have := Fin.succAbove_right_injective heq
      exact Finset.mem_compl.mp hv (this ▸ hu)
    rw [hun, Finset.sum_union hdisj]
  have hsplit_lhs : ∑ a : Fin (r + s + 1), ∑ K : SubFin (r + s) r,
        (∑ b ∈ Finset.univ.erase a, (x a - x b)⁻¹) *
          (MvPolynomial.eval ((x ∘ a.succAbove) ∘ K.1.orderEmbOfFin K.2) f *
            MvPolynomial.eval ((x ∘ a.succAbove) ∘ K.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, K.2]; omega)) g) =
      (∑ a : Fin (r + s + 1), ∑ K : SubFin (r + s) r,
        (∑ b ∈ K.1.map (Fin.succAboveOrderEmb a).toEmbedding, (x a - x b)⁻¹) *
          (MvPolynomial.eval ((x ∘ a.succAbove) ∘ K.1.orderEmbOfFin K.2) f *
            MvPolynomial.eval ((x ∘ a.succAbove) ∘ K.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, K.2]; omega)) g)) +
      (∑ a : Fin (r + s + 1), ∑ K : SubFin (r + s) r,
        (∑ b ∈ K.1ᶜ.map (Fin.succAboveOrderEmb a).toEmbedding, (x a - x b)⁻¹) *
          (MvPolynomial.eval ((x ∘ a.succAbove) ∘ K.1.orderEmbOfFin K.2) f *
            MvPolynomial.eval ((x ∘ a.succAbove) ∘ K.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, K.2]; omega)) g)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ => by rw [hsplit_term a K, add_mul]
  rw [hsplit_lhs]
  congr 1
  · -- First sum: pairs `(a, K)` with `b ∈ K' = K.map a.succAbove` <-> pairs `(B, u)` with `B = insert a K'`, `a = B.orderEmb u`!
    -- Reindex both sides as sums over `Σ (B : SubFin (r + s + 1) (r + 1)), Fin (r + 1)`!
    rw [Finset.sum_sigma']
    conv_rhs =>
      arg 2; ext B
      rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun (p : Σ _ : Fin (r + s + 1), SubFin (r + s) r) _ =>
        let Bset : Finset (Fin (r + s + 1)) := insert p.1 (p.2.1.map (Fin.succAboveOrderEmb p.1).toEmbedding)
        have hBnot : p.1 ∉ p.2.1.map (Fin.succAboveOrderEmb p.1).toEmbedding := by
          simp [Fin.succAbove_ne]
        let B : SubFin (r + s + 1) (r + 1) := ⟨Bset, by rw [Finset.card_insert_of_notMem hBnot, Finset.card_map, p.2.2]⟩
        have hmem : p.1 ∈ Set.range (B.1.orderEmbOfFin B.2) := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self _ _
        (⟨B, Classical.choose hmem⟩ : Σ _ : SubFin (r + s + 1) (r + 1), Fin (r + 1)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro ⟨a₁, K₁⟩ _ ⟨a₂, K₂⟩ _ hEq
      have hB_eq : insert a₁ (K₁.1.map (Fin.succAboveOrderEmb a₁).toEmbedding) =
          insert a₂ (K₂.1.map (Fin.succAboveOrderEmb a₂).toEmbedding) :=
        congrArg (fun z : Σ _ : SubFin (r + s + 1) (r + 1), Fin (r + 1) => z.1.1) hEq
      have ha_eq : a₁ = a₂ := by
        have hB1c : (insert a₁ (K₁.1.map (Fin.succAboveOrderEmb a₁).toEmbedding)).card = r + 1 := by
          rw [Finset.card_insert_of_notMem (by simp [Fin.succAbove_ne]), Finset.card_map, K₁.2]
        have hB2c : (insert a₂ (K₂.1.map (Fin.succAboveOrderEmb a₂).toEmbedding)).card = r + 1 := by
          rw [Finset.card_insert_of_notMem (by simp [Fin.succAbove_ne]), Finset.card_map, K₂.2]
        have h1 := Classical.choose_spec (show ∃ u : Fin (r + 1),
          (insert a₁ (K₁.1.map (Fin.succAboveOrderEmb a₁).toEmbedding)).orderEmbOfFin hB1c u = a₁ from
          by rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self _ _)
        have h2 := Classical.choose_spec (show ∃ u : Fin (r + 1),
          (insert a₂ (K₂.1.map (Fin.succAboveOrderEmb a₂).toEmbedding)).orderEmbOfFin hB2c u = a₂ from
          by rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self _ _)
        have hval : ∀ (z₁ z₂ : Σ _ : SubFin (r + s + 1) (r + 1), Fin (r + 1)), z₁ = z₂ →
            z₁.1.1.orderEmbOfFin z₁.1.2 z₁.2 = z₂.1.1.orderEmbOfFin z₂.1.2 z₂.2 := fun _ _ h => by subst h; rfl
        have := hval _ _ hEq
        dsimp only at this
        rw [h1, h2] at this; exact this
      subst ha_eq
      have hK_map : K₁.1.map (Fin.succAboveOrderEmb a₁).toEmbedding = K₂.1.map (Fin.succAboveOrderEmb a₁).toEmbedding := by
        have h1 : a₁ ∉ K₁.1.map (Fin.succAboveOrderEmb a₁).toEmbedding := by simp [Fin.succAbove_ne]
        have h2 : a₁ ∉ K₂.1.map (Fin.succAboveOrderEmb a₁).toEmbedding := by simp [Fin.succAbove_ne]
        rw [← Finset.erase_insert h1, hB_eq, Finset.erase_insert h2]
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      ext u
      have := Finset.ext_iff.mp hK_map (a₁.succAbove u)
      simpa [Finset.mem_map, Fin.succAbove_right_injective.eq_iff] using this
    · intro ⟨B, u⟩ _
      let a := B.1.orderEmbOfFin B.2 u
      have haB : a ∈ B.1 := Finset.orderEmbOfFin_mem B.1 B.2 u
      let K : SubFin (r + s) r :=
        ⟨Finset.univ.filter fun j : Fin (r + s) => a.succAbove j ∈ B.1, by
          have himg : (Finset.univ.filter fun j : Fin (r + s) => a.succAbove j ∈ B.1).map (Fin.succAboveOrderEmb a).toEmbedding =
              B.1.erase a := by
            ext c; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨Fin.succAbove_ne a j, hj⟩
            · rintro ⟨hne, hcB⟩; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; exact ⟨j, hcB, rfl⟩
          rw [← Finset.card_map (Fin.succAboveOrderEmb a).toEmbedding, himg, Finset.card_erase_of_mem haB, B.2]; omega⟩
      have hKmap : insert a (K.1.map (Fin.succAboveOrderEmb a).toEmbedding) = B.1 := by
        ext c; simp only [K, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩); exact haB; exact hj
        · intro hcB
          by_cases hca : c = a
          · exact Or.inl hca
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hca; exact Or.inr ⟨j, hcB, rfl⟩
      refine ⟨⟨a, K⟩, Finset.mem_univ _, ?_⟩
      apply Sigma.ext (Subtype.ext hKmap)
      -- Match the `Fin (r + 1)` index via `orderEmbOfFin.injective`!
      have hBcard : (insert a (K.1.map (Fin.succAboveOrderEmb a).toEmbedding)).card = r + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [Fin.succAbove_ne]), Finset.card_map, K.2]
      have hB_eq : (⟨insert a (K.1.map (Fin.succAboveOrderEmb a).toEmbedding), hBcard⟩ : SubFin (r + s + 1) (r + 1)) = B :=
        Subtype.ext hKmap
      refine heq_of_eq ?_
      apply (B.1.orderEmbOfFin B.2).injective
      have hspec := Classical.choose_spec (show ∃ v : Fin (r + 1),
        (insert a (K.1.map (Fin.succAboveOrderEmb a).toEmbedding)).orderEmbOfFin hBcard v = a from
        by rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_insert_self a _))
      have hcast : ∀ (S₁ S₂ : SubFin (r + s + 1) (r + 1)) (h : S₁ = S₂) (v : Fin (r + 1)),
          S₁.1.orderEmbOfFin S₁.2 v = S₂.1.orderEmbOfFin S₂.2 v := fun _ _ h _ => by subst h; rfl
      rw [← hcast ⟨insert a (K.1.map (Fin.succAboveOrderEmb a).toEmbedding), hBcard⟩ B hB_eq, hspec]
    · intro ⟨a, K⟩ _
      dsimp only
      let Bset : Finset (Fin (r + s + 1)) := insert a (K.1.map (Fin.succAboveOrderEmb a).toEmbedding)
      have hBnot : a ∉ K.1.map (Fin.succAboveOrderEmb a).toEmbedding := by simp [Fin.succAbove_ne]
      let B : SubFin (r + s + 1) (r + 1) := ⟨Bset, by rw [Finset.card_insert_of_notMem hBnot, Finset.card_map, K.2]⟩
      have hBmem : ∃ v : Fin (r + 1), B.1.orderEmbOfFin B.2 v = a := by
        rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self _ _
      let u := Classical.choose hBmem
      have hu : B.1.orderEmbOfFin B.2 u = a := Classical.choose_spec hBmem
      have hsum_eq : ∑ b ∈ K.1.map (Fin.succAboveOrderEmb a).toEmbedding, (x a - x b)⁻¹ =
          ∑ b ∈ Finset.univ.erase u, (x (B.1.orderEmbOfFin B.2 u) - x (B.1.orderEmbOfFin B.2 b))⁻¹ := by
        rw [hu]
        symm
        refine Finset.sum_bij (fun b _ => B.1.orderEmbOfFin B.2 b)
          (fun b hb => by
            have hm := Finset.orderEmbOfFin_mem B.1 B.2 b
            have hne : B.1.orderEmbOfFin B.2 b ≠ a := hu ▸ (B.1.orderEmbOfFin B.2).injective.ne (Finset.ne_of_mem_erase hb)
            exact (Finset.mem_insert.mp hm).resolve_left hne)
          (fun _ _ _ _ h => (B.1.orderEmbOfFin B.2).injective h)
          (fun c hc => by
            have hcB : c ∈ B.1 := Finset.mem_insert_of_mem hc
            have hmem : c ∈ Set.range (B.1.orderEmbOfFin B.2) := by rw [Finset.range_orderEmbOfFin]; exact hcB
            obtain ⟨b, rfl⟩ := hmem
            refine ⟨b, Finset.mem_erase.mpr ⟨fun h => hBnot ((h ▸ hu) ▸ hc), Finset.mem_univ b⟩, rfl⟩)
          (fun _ _ => rfl)
      have hf_eq : MvPolynomial.eval ((x ∘ a.succAbove) ∘ K.1.orderEmbOfFin K.2) f =
          MvPolynomial.eval ((x ∘ B.1.orderEmbOfFin B.2) ∘ u.succAbove) f := by
        -- Both embeddings enumerate `K.1.map a.succAbove` in strictly increasing order!
        have hord : ∀ i : Fin r, a.succAbove (K.1.orderEmbOfFin K.2 i) = B.1.orderEmbOfFin B.2 (u.succAbove i) := by
          have h1 := orderEmb_erase B.1 B.2 u
          have hBe : B.1.erase (B.1.orderEmbOfFin B.2 u) = K.1.map (Fin.succAboveOrderEmb a).toEmbedding := by
            rw [hu]; exact Finset.erase_insert hBnot
          have hsm : StrictMono (fun i : Fin r => a.succAbove (K.1.orderEmbOfFin K.2 i)) :=
            (Fin.strictMono_succAbove a).comp (K.1.orderEmbOfFin K.2).strictMono
          have hmem : ∀ i : Fin r, a.succAbove (K.1.orderEmbOfFin K.2 i) ∈ B.1.erase (B.1.orderEmbOfFin B.2 u) := fun i => by
            rw [hBe]; exact Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem K.1 K.2 i)
          intro i
          have h2 := congrFun (Finset.orderEmbOfFin_unique (by rw [hBe, Finset.card_map, K.2]) hmem hsm) i
          exact h2.trans (h1 i)
        apply congrArg (fun v => MvPolynomial.eval v _); funext i; exact congrArg x (hord i)
      have hg_eq : MvPolynomial.eval ((x ∘ a.succAbove) ∘ K.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, K.2]; omega)) g =
          MvPolynomial.eval (x ∘ B.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, B.2]; omega)) g := by
        have hBc : B.1ᶜ = K.1ᶜ.map (Fin.succAboveOrderEmb a).toEmbedding := by
          ext c; simp only [B, Bset, Finset.mem_compl, Finset.mem_insert, Finset.mem_map, not_or,
            RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
          constructor
          · rintro ⟨hne, hnot⟩
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨j, fun hj => hnot ⟨j, hj, rfl⟩, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            exact ⟨Fin.succAbove_ne a j, fun ⟨k, hk, heq⟩ => hj (Fin.succAbove_right_injective heq ▸ hk)⟩
        have hord : ∀ i : Fin s, a.succAbove (K.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, K.2]; omega) i) =
            B.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, B.2]; omega) i := by
          have hsm : StrictMono (fun i : Fin s => a.succAbove (K.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, K.2]; omega) i)) :=
            (Fin.strictMono_succAbove a).comp (K.1ᶜ.orderEmbOfFin _).strictMono
          have hmem : ∀ i : Fin s, a.succAbove (K.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, K.2]; omega) i) ∈ B.1ᶜ := fun i => by
            rw [hBc]; exact Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem K.1ᶜ _ i)
          intro i; exact congrFun (Finset.orderEmbOfFin_unique _ hmem hsm) i
        apply congrArg (fun v => MvPolynomial.eval v _); funext i; exact congrArg x (hord i)
      rw [hsum_eq, hf_eq, hg_eq]
      simp only [Function.comp_apply]
      dsimp only [B, Bset, u]
      ring
  · -- Second sum: pairs `(a, K)` with `b ∈ L' = Kᶜ.map a.succAbove` <-> pairs `(A, v)` with `A = K.map a.succAbove`, `a = Aᶜ.orderEmb v`!
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun (p : Σ _ : Fin (r + s + 1), SubFin (r + s) r) _ =>
        let A : SubFin (r + s + 1) r := ⟨p.2.1.map (Fin.succAboveOrderEmb p.1).toEmbedding, by rw [Finset.card_map, p.2.2]⟩
        have haAc : p.1 ∈ A.1ᶜ := Finset.mem_compl.mpr (by simp [A, Fin.succAbove_ne])
        have hAc : A.1ᶜ.card = s + 1 := by rw [Finset.card_compl, Fintype.card_fin, A.2]; omega
        have hmem : ∃ w : Fin (s + 1), A.1ᶜ.orderEmbOfFin hAc w = p.1 := by
          rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact haAc
        (⟨A, Classical.choose hmem⟩ : Σ _ : SubFin (r + s + 1) r, Fin (s + 1)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro ⟨a₁, K₁⟩ _ ⟨a₂, K₂⟩ _ hEq
      have hA_eq : K₁.1.map (Fin.succAboveOrderEmb a₁).toEmbedding = K₂.1.map (Fin.succAboveOrderEmb a₂).toEmbedding :=
        congrArg (fun z : Σ _ : SubFin (r + s + 1) r, Fin (s + 1) => z.1.1) hEq
      have ha_eq : a₁ = a₂ := by
        have hA1c : (K₁.1.map (Fin.succAboveOrderEmb a₁).toEmbedding)ᶜ.card = s + 1 := by
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, K₁.2]; omega
        have hA2c : (K₂.1.map (Fin.succAboveOrderEmb a₂).toEmbedding)ᶜ.card = s + 1 := by
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, K₂.2]; omega
        have h1 := Classical.choose_spec (show ∃ v : Fin (s + 1),
          (K₁.1.map (Fin.succAboveOrderEmb a₁).toEmbedding)ᶜ.orderEmbOfFin hA1c v = a₁ from
          by rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr (by simp [Fin.succAbove_ne]))
        have h2 := Classical.choose_spec (show ∃ v : Fin (s + 1),
          (K₂.1.map (Fin.succAboveOrderEmb a₂).toEmbedding)ᶜ.orderEmbOfFin hA2c v = a₂ from
          by rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr (by simp [Fin.succAbove_ne]))
        have hval : ∀ (z₁ z₂ : Σ _ : SubFin (r + s + 1) r, Fin (s + 1)), z₁ = z₂ →
            z₁.1.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, z₁.1.2]; omega) z₁.2 =
            z₂.1.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, z₂.1.2]; omega) z₂.2 := fun _ _ h => by subst h; rfl
        have := hval _ _ hEq; dsimp only at this; rw [h1, h2] at this; exact this
      subst ha_eq
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      ext u; have := Finset.ext_iff.mp hA_eq (a₁.succAbove u)
      simpa [Finset.mem_map, Fin.succAbove_right_injective.eq_iff] using this
    · intro ⟨A, v⟩ _
      have hAc : A.1ᶜ.card = s + 1 := by rw [Finset.card_compl, Fintype.card_fin, A.2]; omega
      let a := A.1ᶜ.orderEmbOfFin hAc v
      have haAc : a ∈ A.1ᶜ := Finset.orderEmbOfFin_mem A.1ᶜ hAc v
      have ha_notA : a ∉ A.1 := Finset.mem_compl.mp haAc
      let K : SubFin (r + s) r :=
        ⟨Finset.univ.filter fun j : Fin (r + s) => a.succAbove j ∈ A.1, by
          have himg : (Finset.univ.filter fun j : Fin (r + s) => a.succAbove j ∈ A.1).map (Fin.succAboveOrderEmb a).toEmbedding = A.1 := by
            ext c; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro hcA
              have hne : c ≠ a := fun h => ha_notA (h ▸ hcA)
              obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; exact ⟨j, hcA, rfl⟩
          rw [← Finset.card_map (Fin.succAboveOrderEmb a).toEmbedding, himg, A.2]⟩
      have hKmap : K.1.map (Fin.succAboveOrderEmb a).toEmbedding = A.1 := by
        ext c; simp only [K, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
        exact ⟨fun ⟨j, hj, h⟩ => h ▸ hj, fun hcA => by
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (show c ≠ a from fun h => ha_notA (h ▸ hcA)); exact ⟨j, hcA, rfl⟩⟩
      refine ⟨⟨a, K⟩, Finset.mem_univ _, ?_⟩
      apply Sigma.ext (Subtype.ext hKmap)
      refine heq_of_eq ?_
      apply (A.1ᶜ.orderEmbOfFin hAc).injective
      have hKc_card : (K.1.map (Fin.succAboveOrderEmb a).toEmbedding)ᶜ.card = s + 1 := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, K.2]; omega
      have hspec := Classical.choose_spec (show ∃ w : Fin (s + 1),
        (K.1.map (Fin.succAboveOrderEmb a).toEmbedding)ᶜ.orderEmbOfFin hKc_card w = a from
        by rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_compl.mpr (hKmap.symm ▸ ha_notA)))
      have hA_eq : (⟨K.1.map (Fin.succAboveOrderEmb a).toEmbedding, by rw [Finset.card_map, K.2]⟩ : SubFin (r + s + 1) r) = A :=
        Subtype.ext hKmap
      have hcast : ∀ (S₁ S₂ : SubFin (r + s + 1) r) (h : S₁ = S₂) (w : Fin (s + 1)) (h1 : S₁.1ᶜ.card = s + 1) (h2 : S₂.1ᶜ.card = s + 1),
          S₁.1ᶜ.orderEmbOfFin h1 w = S₂.1ᶜ.orderEmbOfFin h2 w := fun _ _ h _ _ _ => by subst h; rfl
      rw [← hcast _ A hA_eq _ hKc_card hAc, hspec]
    · intro ⟨a, K⟩ _
      dsimp only
      let A : SubFin (r + s + 1) r := ⟨K.1.map (Fin.succAboveOrderEmb a).toEmbedding, by rw [Finset.card_map, K.2]⟩
      have hAc : A.1ᶜ.card = s + 1 := by rw [Finset.card_compl, Fintype.card_fin, A.2]; omega
      have hAmem : ∃ w : Fin (s + 1), A.1ᶜ.orderEmbOfFin hAc w = a := by
        rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr (by simp [A, Fin.succAbove_ne])
      let v := Classical.choose hAmem
      have hv : A.1ᶜ.orderEmbOfFin hAc v = a := Classical.choose_spec hAmem
      have hAc_eq : A.1ᶜ = insert a (K.1ᶜ.map (Fin.succAboveOrderEmb a).toEmbedding) := by
        ext c; simp only [A, Finset.mem_compl, Finset.mem_insert, Finset.mem_map,
          RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
        constructor
        · intro hnot
          by_cases hca : c = a
          · exact Or.inl hca
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hca
            exact Or.inr ⟨j, fun hj => hnot ⟨j, hj, rfl⟩, rfl⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · rintro ⟨j, _, heq⟩; exact Fin.succAbove_ne _ j heq
          · rintro ⟨k, hk, heq⟩; exact hj (Fin.succAbove_right_injective heq ▸ hk)
      have hLnot : a ∉ K.1ᶜ.map (Fin.succAboveOrderEmb a).toEmbedding := by simp [Fin.succAbove_ne]
      have hsum_eq : ∑ b ∈ K.1ᶜ.map (Fin.succAboveOrderEmb a).toEmbedding, (x a - x b)⁻¹ =
          ∑ b ∈ Finset.univ.erase v, (x (A.1ᶜ.orderEmbOfFin hAc v) - x (A.1ᶜ.orderEmbOfFin hAc b))⁻¹ := by
        rw [hv]; symm
        refine Finset.sum_bij (fun b _ => A.1ᶜ.orderEmbOfFin hAc b)
          (fun b hb => by
            have hm : A.1ᶜ.orderEmbOfFin hAc b ∈ insert a (K.1ᶜ.map (Fin.succAboveOrderEmb a).toEmbedding) :=
              hAc_eq ▸ Finset.orderEmbOfFin_mem A.1ᶜ hAc b
            have hne : A.1ᶜ.orderEmbOfFin hAc b ≠ a := hv ▸ (A.1ᶜ.orderEmbOfFin hAc).injective.ne (Finset.ne_of_mem_erase hb)
            exact (Finset.mem_insert.mp hm).resolve_left hne)
          (fun _ _ _ _ h => (A.1ᶜ.orderEmbOfFin hAc).injective h)
          (fun c hc => by
            have hcAc : c ∈ A.1ᶜ := hAc_eq ▸ Finset.mem_insert_of_mem hc
            have hmem : c ∈ Set.range (A.1ᶜ.orderEmbOfFin hAc) := by rw [Finset.range_orderEmbOfFin]; exact hcAc
            obtain ⟨b, rfl⟩ := hmem
            refine ⟨b, Finset.mem_erase.mpr ⟨fun h => hLnot ((h ▸ hv) ▸ hc), Finset.mem_univ b⟩, rfl⟩)
          (fun _ _ => rfl)
      have hf_eq : MvPolynomial.eval ((x ∘ a.succAbove) ∘ K.1.orderEmbOfFin K.2) f =
          MvPolynomial.eval (x ∘ A.1.orderEmbOfFin A.2) f := by
        have hord : ∀ i : Fin r, a.succAbove (K.1.orderEmbOfFin K.2 i) = A.1.orderEmbOfFin A.2 i := by
          have hsm : StrictMono (fun i : Fin r => a.succAbove (K.1.orderEmbOfFin K.2 i)) :=
            (Fin.strictMono_succAbove a).comp (K.1.orderEmbOfFin K.2).strictMono
          have hmem : ∀ i : Fin r, a.succAbove (K.1.orderEmbOfFin K.2 i) ∈ A.1 := fun i =>
            Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem K.1 K.2 i)
          intro i; exact congrFun (Finset.orderEmbOfFin_unique A.2 hmem hsm) i
        apply congrArg (fun v => MvPolynomial.eval v _); funext i; exact congrArg x (hord i)
      have hg_eq : MvPolynomial.eval ((x ∘ a.succAbove) ∘ K.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, K.2]; omega)) g =
          MvPolynomial.eval ((x ∘ A.1ᶜ.orderEmbOfFin hAc) ∘ v.succAbove) g := by
        have hord : ∀ i : Fin s, a.succAbove (K.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, K.2]; omega) i) =
            A.1ᶜ.orderEmbOfFin hAc (v.succAbove i) := by
          have h1 := orderEmb_erase A.1ᶜ hAc v
          have hAe : A.1ᶜ.erase (A.1ᶜ.orderEmbOfFin hAc v) = K.1ᶜ.map (Fin.succAboveOrderEmb a).toEmbedding := by
            rw [hv, hAc_eq]; exact Finset.erase_insert hLnot
          have hsm : StrictMono (fun i : Fin s => a.succAbove (K.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, K.2]; omega) i)) :=
            (Fin.strictMono_succAbove a).comp (K.1ᶜ.orderEmbOfFin _).strictMono
          have hmem : ∀ i : Fin s, a.succAbove (K.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, K.2]; omega) i) ∈
              A.1ᶜ.erase (A.1ᶜ.orderEmbOfFin hAc v) := fun i => by
            rw [hAe]; exact Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem K.1ᶜ _ i)
          intro i
          exact (congrFun (Finset.orderEmbOfFin_unique (by rw [hAe, Finset.card_map, Finset.card_compl, Fintype.card_fin, K.2]; omega) hmem hsm) i).trans (h1 i)
        apply congrArg (fun v => MvPolynomial.eval v _); funext i; exact congrArg x (hord i)
      rw [hsum_eq, hf_eq, hg_eq]
      simp only [Function.comp_apply]
      dsimp only [A, v]
      ring

/-! ## Section 4: Grading, MacMahon `q`-Catalan Polynomials, Global Ceiling, and All-`p` Lower Bound -/

/-- Sum of `0, 1, ..., r - 1` equals `r * (r - 1) / 2`. -/
lemma sum_fin_val (r : ℕ) : ∑ j : Fin r, j.1 = r * (r - 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    rw [ih]
    have h2 : 2 ∣ r * (r - 1) := by
      cases r with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    obtain ⟨c, hc⟩ := h2
    have h2' : (r + 1) * r = 2 * (c + r) := by
      cases r with
      | zero => simp at hc; omega
      | succ m => simp only [Nat.add_sub_cancel] at hc; linarith
    rw [hc, h2', Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]

/-- Strictly increasing `ℕ`-valued sequence on `Fin r` satisfies `j ≤ f j`. -/
lemma strictMono_ge_val {r : ℕ} {f : Fin r → ℕ} (hf : StrictMono f) : ∀ j : Fin r, j.1 ≤ f j := by
  intro ⟨j, hj⟩
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 : f ⟨j, by omega⟩ < f ⟨j + 1, hj⟩ := hf (Fin.lt_def.mpr (Nat.lt_succ_self j))
    dsimp only at h1 ⊢
    omega

lemma sum_subNat_ge {r : ℕ} (S : SubNat r) : r * (r - 1) / 2 ≤ ∑ x ∈ S.1, x := by
  have hbij : ∑ x ∈ S.1, x = ∑ j : Fin r, S.1.orderEmbOfFin S.2 j := by
    symm
    refine Finset.sum_bij (fun j _ => S.1.orderEmbOfFin S.2 j)
      (fun j _ => Finset.orderEmbOfFin_mem S.1 S.2 j)
      (fun _ _ _ _ h => (S.1.orderEmbOfFin S.2).injective h)
      (fun x hx => by
        have hm : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨j, rfl⟩ := hm; exact ⟨j, Finset.mem_univ j, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij, ← sum_fin_val r]
  exact Finset.sum_le_sum fun j _ => strictMono_ge_val (S.1.orderEmbOfFin S.2).strictMono j

lemma sum_subFin_ge {q r : ℕ} (K : SubFin q r) : r * (r - 1) / 2 ≤ ∑ x ∈ K.1, x.1 := by
  let S : SubNat r := ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩
  have h := sum_subNat_ge S
  simpa [S, Finset.sum_map] using h

/-- Partition-degree grading `degSubNat S = ∑ x ∈ S, x - r(r-1)/2` on `SubNat r`. -/
def degSubNat {r : ℕ} (S : SubNat r) : ℕ :=
  (∑ x ∈ S.1, x) - r * (r - 1) / 2

/-- Partition-degree grading `degSubFin K = ∑ x ∈ K, x - r(r-1)/2` on `SubFin q r`. -/
def degSubFin {q r : ℕ} (K : SubFin q r) : ℕ :=
  (∑ x ∈ K.1, x.1) - r * (r - 1) / 2

lemma degSubNat_map_val {q r : ℕ} (K : SubFin q r) :
    degSubNat (⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩ : SubNat r) = degSubFin K := by
  simp [degSubNat, degSubFin, Finset.sum_map]

/-- Every element `x ∈ S` of a degree-`d` `r`-subset satisfies `x ≤ d + r - 1` (hence `x < d + r`). -/
lemma mem_subNat_lt_deg_add {r : ℕ} (S : SubNat r) {x : ℕ} (hx : x ∈ S.1) :
    x < degSubNat S + r := by
  have hr : 1 ≤ r := by
    have hpos : 0 < S.1.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  let Se : SubNat (r - 1) := ⟨S.1.erase x, by rw [Finset.card_erase_of_mem hx, S.2]⟩
  have hge := sum_subNat_ge Se
  have hsum : ∑ y ∈ S.1, y = x + ∑ y ∈ Se.1, y := by
    simp only [Se]; exact (Finset.add_sum_erase S.1 id hx).symm
  have hdiff : r * (r - 1) / 2 = (r - 1) * (r - 1 - 1) / 2 + (r - 1) := by
    have h1 := sum_fin_val r
    cases r with
    | zero => omega
    | succ m =>
      rw [Fin.sum_univ_castSucc] at h1
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel] at h1 ⊢
      rw [sum_fin_val m] at h1
      omega
  have hgeS := sum_subNat_ge S
  simp only [degSubNat]
  rw [hsum, hdiff] at hgeS ⊢
  omega

/-- Finite set of all `S : SubNat r` of partition degree `d`. -/
def subNatDegFinset (r d : ℕ) : Finset (SubNat r) :=
  (((Finset.range (d + r)).powersetCard r).attach.map
    ⟨fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩, fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩).filter
    (fun S => degSubNat S = d)

lemma mem_subNatDegFinset {r d : ℕ} (S : SubNat r) :
    S ∈ subNatDegFinset r d ↔ degSubNat S = d := by
  simp only [subNatDegFinset, Finset.mem_filter, Finset.mem_map, Finset.mem_attach,
    Function.Embedding.coeFn_mk, true_and, Subtype.exists, Finset.mem_powersetCard,
    Finset.subset_iff, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hd
    refine ⟨⟨S.1, ⟨fun x hx => hd ▸ mem_subNat_lt_deg_add S hx, S.2⟩, Subtype.ext rfl⟩, hd⟩

/-- Finite set of all `S : SubNat r` with shifted degree `degSubNat S + 1 = d`. -/
def subNatShiftFinset (r d : ℕ) : Finset (SubNat r) :=
  if d = 0 then ∅ else subNatDegFinset r (d - 1)

lemma mem_subNatShiftFinset {r d : ℕ} (S : SubNat r) :
    S ∈ subNatShiftFinset r d ↔ degSubNat S + 1 = d := by
  unfold subNatShiftFinset
  split_ifs with hd
  · subst hd; simp
  · rw [mem_subNatDegFinset]; omega

/-- Homogeneous degree-`d` subspace of `⋀^r ℂ[t]`. -/
def extDegSubmodule (r d : ℕ) : Submodule ℂ (ExtPoly r) where
  carrier := {ω | ∀ S ∈ ω.support, degSubNat S = d}
  zero_mem' := by simp
  add_mem' {x y} hx hy S hS := by
    rcases Finset.mem_union.mp (Finsupp.support_add hS) with h | h
    · exact hx S h
    · exact hy S h
  smul_mem' c {x} hx S hS := hx S (Finsupp.support_smul hS)

/-- Shifted degree-`d` subspace of `⋀^r ℂ[t]` (`degSubNat S + 1 = d`; equals `⊥` at `d = 0`). -/
def extShiftSubmodule (r d : ℕ) : Submodule ℂ (ExtPoly r) where
  carrier := {ω | ∀ S ∈ ω.support, degSubNat S + 1 = d}
  zero_mem' := by simp
  add_mem' {x y} hx hy S hS := by
    rcases Finset.mem_union.mp (Finsupp.support_add hS) with h | h
    · exact hx S h
    · exact hy S h
  smul_mem' c {x} hx S hS := hx S (Finsupp.support_smul hS)

/-- Coordinate equivalence `extDegSubmodule r d ≃ₗ[ℂ] (subNatDegFinset r d → ℂ)`. -/
def extDegEquiv (r d : ℕ) : extDegSubmodule r d ≃ₗ[ℂ] (subNatDegFinset r d → ℂ) where
  toFun ω S := ω.1 S.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨∑ S ∈ (subNatDegFinset r d).attach, Finsupp.single S.1 (f S), by
    intro T hT
    have hmem : T ∈ (subNatDegFinset r d).attach.biUnion fun S => (Finsupp.single S.1 (f S)).support :=
      Finsupp.support_finset_sum hT
    obtain ⟨S, _, hTS⟩ := Finset.mem_biUnion.mp hmem
    have hEq : T = S.1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hTS)
    exact hEq ▸ (mem_subNatDegFinset S.1).mp S.2⟩
  left_inv ω := by
    apply Subtype.ext; ext T
    simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
    by_cases hT : T ∈ subNatDegFinset r d
    · rw [Finset.sum_eq_single ⟨T, hT⟩]
      · simp
      · intro S _ hne; exact if_neg fun h => hne (Subtype.ext h)
      · intro h; exact absurd (Finset.mem_attach _ _) h
    · rw [Finset.sum_eq_zero fun S _ => if_neg fun h => hT (by rw [← h]; exact S.2)]
      by_contra hne
      have hsupp : T ∈ ω.1.support := Finsupp.mem_support_iff.mpr (Ne.symm hne)
      exact hT ((mem_subNatDegFinset T).mpr (ω.2 T hsupp))
  right_inv f := by
    ext S
    simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hne; exact if_neg fun h => hne (Subtype.ext h)
    · intro h; exact absurd (Finset.mem_attach _ _) h

/-- Coordinate equivalence `extShiftSubmodule r d ≃ₗ[ℂ] (subNatShiftFinset r d → ℂ)`. -/
def extShiftEquiv (r d : ℕ) : extShiftSubmodule r d ≃ₗ[ℂ] (subNatShiftFinset r d → ℂ) where
  toFun ω S := ω.1 S.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨∑ S ∈ (subNatShiftFinset r d).attach, Finsupp.single S.1 (f S), by
    intro T hT
    have hmem : T ∈ (subNatShiftFinset r d).attach.biUnion fun S => (Finsupp.single S.1 (f S)).support :=
      Finsupp.support_finset_sum hT
    obtain ⟨S, _, hTS⟩ := Finset.mem_biUnion.mp hmem
    have hEq : T = S.1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hTS)
    exact hEq ▸ (mem_subNatShiftFinset S.1).mp S.2⟩
  left_inv ω := by
    apply Subtype.ext; ext T
    simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
    by_cases hT : T ∈ subNatShiftFinset r d
    · rw [Finset.sum_eq_single ⟨T, hT⟩]
      · simp
      · intro S _ hne; exact if_neg fun h => hne (Subtype.ext h)
      · intro h; exact absurd (Finset.mem_attach _ _) h
    · rw [Finset.sum_eq_zero fun S _ => if_neg fun h => hT (by rw [← h]; exact S.2)]
      by_contra hne
      have hsupp : T ∈ ω.1.support := Finsupp.mem_support_iff.mpr (Ne.symm hne)
      exact hT ((mem_subNatShiftFinset T).mpr (ω.2 T hsupp))
  right_inv f := by
    ext S
    simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hne; exact if_neg fun h => hne (Subtype.ext h)
    · intro h; exact absurd (Finset.mem_attach _ _) h

lemma finrank_extDegSubmodule (r d : ℕ) :
    Module.finrank ℂ (extDegSubmodule r d) = (subNatDegFinset r d).card := by
  rw [LinearEquiv.finrank_eq (extDegEquiv r d), Module.finrank_pi, Fintype.card_coe]

lemma finrank_extShiftSubmodule (r d : ℕ) :
    Module.finrank ℂ (extShiftSubmodule r d) = (subNatShiftFinset r d).card := by
  rw [LinearEquiv.finrank_eq (extShiftEquiv r d), Module.finrank_pi, Fintype.card_coe]

/-- Homogeneous degree-`d` subspace of `⋀^r (ℂ[t]/(t^q))`. -/
def extModDegSubmodule (q r d : ℕ) : Submodule ℂ (SubFin q r → ℂ) where
  carrier := {v | ∀ K : SubFin q r, v K ≠ 0 → degSubFin K = d}
  zero_mem' := by simp
  add_mem' {x y} hx hy K hne := by
    by_cases h1 : x K = 0
    · exact hy K (by simpa [h1] using hne)
    · exact hx K h1
  smul_mem' c {x} hx K hne := hx K (right_ne_zero_of_mul hne)

/-- Shifted degree-`d` subspace of `⋀^r (ℂ[t]/(t^q))` (`degSubFin K + 1 = d`). -/
def extModShiftSubmodule (q r d : ℕ) : Submodule ℂ (SubFin q r → ℂ) where
  carrier := {v | ∀ K : SubFin q r, v K ≠ 0 → degSubFin K + 1 = d}
  zero_mem' := by simp
  add_mem' {x y} hx hy K hne := by
    by_cases h1 : x K = 0
    · exact hy K (by simpa [h1] using hne)
    · exact hx K h1
  smul_mem' c {x} hx K hne := hx K (right_ne_zero_of_mul hne)

lemma finrank_extModDegSubmodule (q r d : ℕ) :
    Module.finrank ℂ (extModDegSubmodule q r d) =
      ((Finset.univ : Finset (SubFin q r)).filter fun K => degSubFin K = d).card := by
  let S := (Finset.univ : Finset (SubFin q r)).filter fun K => degSubFin K = d
  let e : extModDegSubmodule q r d ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun v K => v.1 K.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun K => if h : K ∈ S then f ⟨K, h⟩ else 0, fun K hne => by
        by_cases h : K ∈ S
        · exact (Finset.mem_filter.mp h).2
        · simp [h] at hne⟩
      left_inv := fun v => Subtype.ext (funext fun K => by
        dsimp only
        by_cases h : K ∈ S
        · simp [h]
        · simp only [h, ↓reduceDIte]
          by_contra hne
          exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ K, v.2 K (Ne.symm hne)⟩))
      right_inv := fun f => funext fun K => by simp [K.2] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_coe]

lemma finrank_extModShiftSubmodule (q r d : ℕ) :
    Module.finrank ℂ (extModShiftSubmodule q r d) =
      ((Finset.univ : Finset (SubFin q r)).filter fun K => degSubFin K + 1 = d).card := by
  let S := (Finset.univ : Finset (SubFin q r)).filter fun K => degSubFin K + 1 = d
  let e : extModShiftSubmodule q r d ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun v K => v.1 K.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun K => if h : K ∈ S then f ⟨K, h⟩ else 0, fun K hne => by
        by_cases h : K ∈ S
        · exact (Finset.mem_filter.mp h).2
        · simp [h] at hne⟩
      left_inv := fun v => Subtype.ext (funext fun K => by
        dsimp only
        by_cases h : K ∈ S
        · simp [h]
        · simp only [h, ↓reduceDIte]
          by_contra hne
          exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ K, v.2 K (Ne.symm hne)⟩))
      right_inv := fun f => funext fun K => by simp [K.2] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_coe]

/-- Exact action of `TtildeBasis r S` on partition degree: every output basis element `T` has
`degSubNat T + 1 = degSubNat S`. -/
lemma TtildeBasis_deg {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (S : SubNat r)
    {T : SubNat (r + 1)} (hT : T ∈ (TtildeBasis (R := R) r S).support) :
    degSubNat T + 1 = degSubNat S := by
  unfold TtildeBasis at hT
  rw [if_neg (by omega)] at hT
  have hmem := Finsupp.support_finset_sum hT
  obtain ⟨A, hA, hTA⟩ := Finset.mem_biUnion.mp hmem
  have hAsub : A ⊆ S.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hAlt : A.card < r := (Finset.mem_filter.mp hA).2
  have hTA' := Finsupp.support_smul hTA
  cases hsh : shiftSubset S A with
  | none => rw [hsh] at hTA'; simp at hTA'
  | some S' =>
    rw [hsh] at hTA'
    dsimp only at hTA'
    unfold wedgeMonoBasis at hTA'
    by_cases hnot : r - 1 - A.card ∉ S'.1
    · rw [dif_pos hnot] at hTA'
      have hsingle := Finsupp.support_smul hTA'
      have hTeq : T = ⟨insert (r - 1 - A.card) S'.1, by rw [Finset.card_insert_of_notMem hnot, S'.2]⟩ :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hsingle)
      -- Compute `∑ x ∈ S'.1, x = (∑ x ∈ S.1, x) + A.card`:
      have hS'_def : S'.1 = S.1.image (fun x => if x ∈ A then x + 1 else x) := by
        unfold shiftSubset at hsh
        dsimp only at hsh
        split_ifs at hsh with hc
        exact congrArg Subtype.val (Option.some.inj hsh).symm
      have hinj : Set.InjOn (fun x => if x ∈ A then x + 1 else x) S.1 := by
        have hcard : (S.1.image (fun x => if x ∈ A then x + 1 else x)).card = S.1.card := by
          rw [← hS'_def, S'.2, S.2]
        exact Finset.injOn_of_card_image_eq hcard
      have hsum_S' : ∑ x ∈ S'.1, x = (∑ x ∈ S.1, x) + A.card := by
        rw [hS'_def, Finset.sum_image hinj]
        have hsplit : ∑ x ∈ S.1, (if x ∈ A then x + 1 else x) =
            ∑ x ∈ S.1, (x + if x ∈ A then 1 else 0) :=
          Finset.sum_congr rfl fun x _ => by split_ifs <;> omega
        rw [hsplit, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hAsub, Nat.cast_id]
      have hsum_T : ∑ x ∈ T.1, x = (∑ x ∈ S.1, x) + r - 1 := by
        rw [hTeq, Finset.sum_insert hnot, hsum_S']; omega
      have htri : (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
        have h1 := sum_fin_val (r + 1)
        rw [Fin.sum_univ_castSucc] at h1
        simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel] at h1
        rw [sum_fin_val r] at h1
        omega
      have hgeT := sum_subNat_ge T
      have hgeS := sum_subNat_ge S
      simp only [degSubNat, Nat.add_sub_cancel] at hgeT ⊢
      omega
    · rw [dif_neg hnot] at hTA'; simp at hTA'

/-- Exact projection of monomial basis elements under `π_{t^q}`. -/
lemma extProj_X_pow_single (q r : ℕ) (S : SubNat r) (K : SubFin q r) :
    extProj (Polynomial.X ^ q) q r (Finsupp.single S 1) K =
      if K.1.map Fin.valEmbedding = S.1 then 1 else 0 := by
  simp only [extProj, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
    extProjBasis]
  have hmod : ∀ m : ℕ, (Polynomial.X ^ m : ℂ[X]) %ₘ (Polynomial.X ^ q) =
      if m < q then Polynomial.X ^ m else 0 := fun m => by
    split_ifs with hm
    · exact (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow q)).mpr
        (by rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]; exact_mod_cast hm)
    · have hdvd : (Polynomial.X ^ q : ℂ[X]) ∣ Polynomial.X ^ m :=
        pow_dvd_pow Polynomial.X (Nat.le_of_not_lt hm)
      exact Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow q) |>.mpr hdvd
  have hM : (Matrix.of fun i j : Fin r =>
        ((Polynomial.X ^ (S.1.orderEmbOfFin S.2 j) : ℂ[X]) %ₘ Polynomial.X ^ q).coeff
          (K.1.orderEmbOfFin K.2 i).1) =
      Matrix.of fun i j : Fin r =>
        if S.1.orderEmbOfFin S.2 j = (K.1.orderEmbOfFin K.2 i).1 then (1 : ℂ) else 0 := by
    ext i j
    simp only [Matrix.of_apply, hmod]
    split_ifs with hlt heq
    · rw [Polynomial.coeff_X_pow, if_pos heq.symm]
    · rw [Polynomial.coeff_X_pow, if_neg (Ne.symm heq)]
    · have := (K.1.orderEmbOfFin K.2 i).2; omega
    · simp
  rw [hM]
  by_cases hKS : K.1.map Fin.valEmbedding = S.1
  · rw [if_pos hKS]
    have hord : ∀ j : Fin r, S.1.orderEmbOfFin S.2 j = (K.1.orderEmbOfFin K.2 j).1 := by
      have hsm : StrictMono (fun j : Fin r => (K.1.orderEmbOfFin K.2 j).1) := (K.1.orderEmbOfFin K.2).strictMono
      have hmem : ∀ j : Fin r, (K.1.orderEmbOfFin K.2 j).1 ∈ S.1 := fun j =>
        hKS ▸ Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem K.1 K.2 j)
      intro j; exact (congrFun (Finset.orderEmbOfFin_unique S.2 hmem hsm) j).symm
    have h1 : (Matrix.of fun i j : Fin r =>
          if S.1.orderEmbOfFin S.2 j = (K.1.orderEmbOfFin K.2 i).1 then (1 : ℂ) else 0) = 1 := by
      ext i j
      rw [Matrix.of_apply, hord j, Matrix.one_apply]
      have hiff : (K.1.orderEmbOfFin K.2 j).1 = (K.1.orderEmbOfFin K.2 i).1 ↔ i = j := by
        rw [← Fin.ext_iff, (K.1.orderEmbOfFin K.2).injective.eq_iff, eq_comm]
      simp [hiff]
    rw [h1, Matrix.det_one]
  · rw [if_neg hKS]
    have hex : ∃ x ∈ S.1, x ∉ K.1.map Fin.valEmbedding := by
      by_contra hall; push_neg at hall
      exact hKS (Finset.eq_of_subset_of_card_le hall (by rw [Finset.card_map, K.2, S.2])).symm
    obtain ⟨x, hxS, hxnot⟩ := hex
    have hmem : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hxS
    obtain ⟨j, rfl⟩ := hmem
    refine Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_
    simp only [Matrix.of_apply]
    exact if_neg fun h => hxnot (by rw [h]; exact Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem K.1 K.2 i))

/-- Degree-`d` restriction `TtildeDeg r d : (⋀^r ℂ[t])_d → (⋀^{r+1} ℂ[t])_{d' = d}`. -/
def TtildeDeg (r d : ℕ) (hr : 1 ≤ r) :
    extDegSubmodule r d →ₗ[ℂ] extShiftSubmodule (r + 1) d where
  toFun ω := ⟨Ttilde r ω.1, fun T hT => by
    have hsum : Ttilde r ω.1 = ∑ S ∈ ω.1.support, ω.1 S • TtildeBasis r S := by
      conv_lhs => rw [← Finsupp.sum_single ω.1, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun S _ => by rw [TtildeR_single]
    rw [hsum] at hT
    obtain ⟨S, hS, hTS⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hT)
    have hTB := Finsupp.support_smul hTS
    rw [TtildeBasis_deg hr S hTB, ω.2 S hS]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Degree-`d` restriction of the nilpotent operator `T̃_{r, t^q}` from degree `d` to shifted degree `d`. -/
def TtildeModDeg (q r d : ℕ) (hr : 1 ≤ r) :
    extModDegSubmodule q r d →ₗ[ℂ] extModShiftSubmodule q (r + 1) d where
  toFun v := ⟨TtildeMod (Polynomial.X ^ q) q r v.1, fun M hne => by
    simp only [TtildeMod, LinearMap.comp_apply, extLift, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hne
    obtain ⟨K, _, hKne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hvK : v.1 K ≠ 0 := left_ne_zero_of_mul hKne
    have hTK : extProj (Polynomial.X ^ q) q (r + 1)
        (Ttilde r (Finsupp.single ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩ 1)) M ≠ 0 :=
      right_ne_zero_of_mul hKne
    rw [TtildeR_single, one_smul] at hTK
    have hsum : TtildeBasis (R := ℂ) r ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩ =
        ∑ T ∈ (TtildeBasis (R := ℂ) r ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩).support,
          (TtildeBasis (R := ℂ) r ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩ T) • Finsupp.single T 1 := by
      conv_lhs => rw [← Finsupp.sum_single (TtildeBasis (R := ℂ) r _), Finsupp.sum]
      refine Finset.sum_congr rfl fun T _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsum, map_sum, Finset.sum_apply] at hTK
    obtain ⟨T, hT, hTne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hTK
    rw [map_smul, Pi.smul_apply, smul_eq_mul, extProj_X_pow_single] at hTne
    have hMT : M.1.map Fin.valEmbedding = T.1 := by
      by_contra hneMT; simp [hneMT] at hTne
    have hdegT := TtildeBasis_deg hr ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩ hT
    rw [degSubNat_map_val K, v.2 K hvK] at hdegT
    have hdegM : degSubFin M = degSubNat T := by
      rw [← degSubNat_map_val M]; simp only [degSubNat, hMT]
    rw [hdegM, hdegT]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Gaussian `q`-binomial polynomial `[n choose k]_q ∈ ℤ[X]`. -/
def qBinom (n k : ℕ) : ℤ[X] :=
  ∑ K : SubFin n k, Polynomial.X ^ (degSubFin K)

lemma qBinom_coeff (n k d : ℕ) :
    (qBinom n k).coeff d = (((Finset.univ : Finset (SubFin n k)).filter fun K => degSubFin K = d).card : ℤ) := by
  simp only [qBinom, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  congr 1; congr 1; ext K; simp [eq_comm]

lemma qBinom_eval_one (n k : ℕ) : (qBinom n k).eval 1 = (Nat.choose n k : ℤ) := by
  simp only [qBinom, Polynomial.eval_finset_sum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have heq : SubFin n k ≃ Finset.powersetCard k (Finset.univ : Finset (Fin n)) :=
    { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma qBinom_zero_right (n : ℕ) : qBinom n 0 = 1 := by
  unfold qBinom
  let S0 : SubFin n 0 := ⟨∅, rfl⟩
  rw [Finset.sum_eq_single S0]
  · simp [S0, degSubFin]
  · intro K _ hne; exact absurd (Subtype.ext (Finset.card_eq_zero.mp K.2)) hne
  · intro h; exact absurd (Finset.mem_univ S0) h

lemma qBinom_pascal_top {n k : ℕ} (hk : k ≤ n) :
    qBinom (n + 1) (k + 1) = qBinom n (k + 1) + Polynomial.X ^ (n - k) * qBinom n k := by
  unfold qBinom
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun K : SubFin (n + 1) (k + 1) => Fin.last n ∉ K.1),
    Finset.mul_sum]
  have huncast : ∀ (S : Finset (Fin (n + 1))) (hnot : Fin.last n ∉ S),
      let S0 : Finset (Fin n) := S.attach.image fun x => ⟨x.1.1, by
        have hne : x.1 ≠ Fin.last n := fun h => hnot (h ▸ x.2)
        have := x.1.2; have : x.1.1 ≠ n := fun h => hne (Fin.ext h); omega⟩
      S0.map Fin.castSuccEmb = S ∧ (∑ x ∈ S0, x.1) = ∑ x ∈ S, x.1 := by
    intro S hnot S0
    constructor
    · ext u; simp only [S0, Finset.mem_map, Finset.mem_image, Finset.mem_attach, Subtype.exists,
        true_and, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨v, ⟨z, hz, hzv⟩, hvu⟩
        have hzu : z = u := Fin.ext (by rw [← hvu, Fin.val_castSucc, ← hzv])
        exact hzu ▸ hz
      · intro hu
        have hne : u ≠ Fin.last n := fun h => hnot (h ▸ hu)
        have : u.1 ≠ n := fun h => hne (Fin.ext h)
        exact ⟨⟨u.1, by have := u.2; omega⟩, ⟨u, hu, rfl⟩, Fin.ext rfl⟩
    · simp only [S0]
      rw [Finset.sum_image (by intro a _ b _ h; dsimp only at h; exact Subtype.ext (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)))]
      simpa using (Finset.sum_attach S (fun x : Fin (n + 1) => x.1))
  congr 1
  · refine Finset.sum_bij (fun K hK =>
        let S0 : Finset (Fin n) := K.1.attach.image fun x => ⟨x.1.1, by
          have hne : x.1 ≠ Fin.last n := fun h => (Finset.mem_filter.mp hK).2 (h ▸ x.2)
          have := x.1.2; have : x.1.1 ≠ n := fun h => hne (Fin.ext h); omega⟩
        (⟨S0, by have := congrArg Finset.card (huncast K.1 (Finset.mem_filter.mp hK).2).1; rw [Finset.card_map, K.2] at this; exact this⟩ : SubFin n (k + 1)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro K₁ hK₁ K₂ hK₂ hEq
      have hm := congrArg (fun S : SubFin n (k + 1) => S.1.map Fin.castSuccEmb) hEq
      exact Subtype.ext (by rw [← (huncast K₁.1 (Finset.mem_filter.mp hK₁).2).1, ← (huncast K₂.1 (Finset.mem_filter.mp hK₂).2).1]; exact hm)
    · intro K' _
      refine ⟨⟨K'.1.map Fin.castSuccEmb, by rw [Finset.card_map, K'.2]⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.castSucc_ne_last]⟩, Subtype.ext ?_⟩
      ext u; simp only [Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Finset.mem_map, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨z, ⟨v, hv, hvz⟩, hzu⟩
        have : v = u := Fin.ext (by rw [← congrArg Fin.val hzu]; dsimp only [Fin.val_mk]; rw [← hvz, Fin.val_castSucc])
        exact this ▸ hv
      · intro hu; exact ⟨u.castSucc, ⟨u, hu, rfl⟩, Fin.ext rfl⟩
    · intro K hK
      have hsum := (huncast K.1 (Finset.mem_filter.mp hK).2).2
      simp only [degSubFin, hsum]
  · refine Finset.sum_bij (fun K hK =>
        let Ke := K.1.erase (Fin.last n)
        let S0 : Finset (Fin n) := Ke.attach.image fun x => ⟨x.1.1, by
          have hne : x.1 ≠ Fin.last n := (Finset.mem_erase.mp x.2).1
          have := x.1.2; have : x.1.1 ≠ n := fun h => hne (Fin.ext h); omega⟩
        have hmem : Fin.last n ∈ K.1 := not_not.mp (Finset.mem_filter.mp hK).2
        (⟨S0, by
          have hcard := congrArg Finset.card (huncast Ke (Finset.notMem_erase _ _)).1
          rw [Finset.card_map, Finset.card_erase_of_mem hmem, K.2, Nat.add_sub_cancel] at hcard
          exact hcard⟩ : SubFin n k))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro K₁ hK₁ K₂ hK₂ hEq
      have hm1 : Fin.last n ∈ K₁.1 := not_not.mp (Finset.mem_filter.mp hK₁).2
      have hm2 : Fin.last n ∈ K₂.1 := not_not.mp (Finset.mem_filter.mp hK₂).2
      have her : K₁.1.erase (Fin.last n) = K₂.1.erase (Fin.last n) := by
        rw [← (huncast (K₁.1.erase (Fin.last n)) (Finset.notMem_erase _ _)).1,
            ← (huncast (K₂.1.erase (Fin.last n)) (Finset.notMem_erase _ _)).1]
        exact congrArg (fun S : SubFin n k => S.1.map Fin.castSuccEmb) hEq
      exact Subtype.ext (by rw [← Finset.insert_erase hm1, ← Finset.insert_erase hm2, her])
    · intro K' _
      have hnot_last : Fin.last n ∉ K'.1.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      refine ⟨⟨insert (Fin.last n) (K'.1.map Fin.castSuccEmb),
        by rw [Finset.card_insert_of_notMem hnot_last, Finset.card_map, K'.2]⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Subtype.ext ?_⟩
      dsimp only
      ext u; simp only [Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Finset.erase_insert hnot_last, Finset.mem_map, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨z, ⟨v, hv, hvz⟩, hzu⟩
        have : v = u := Fin.ext (by rw [← congrArg Fin.val hzu]; dsimp only [Fin.val_mk]; rw [← hvz, Fin.val_castSucc])
        exact this ▸ hv
      · intro hu; exact ⟨u.castSucc, ⟨u, hu, rfl⟩, Fin.ext rfl⟩
    · intro K hK
      have hmem : Fin.last n ∈ K.1 := not_not.mp (Finset.mem_filter.mp hK).2
      have hsum_er := (huncast (K.1.erase (Fin.last n)) (Finset.notMem_erase _ _)).2
      have hsum : ∑ x ∈ K.1, x.1 = n + ∑ x ∈ ((K.1.erase (Fin.last n)).attach.image fun x => (⟨x.1.1, by
            have := x.1.2; have : x.1.1 ≠ n := fun h => (Finset.mem_erase.mp x.2).1 (Fin.ext h); omega⟩ : Fin n)), x.1 := by
        rw [hsum_er]
        have ha := Finset.add_sum_erase K.1 (fun x : Fin (n + 1) => x.1) hmem
        simpa [Fin.val_last] using ha.symm
      have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        have h1 := sum_fin_val (k + 1)
        rw [Fin.sum_univ_castSucc] at h1
        simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel] at h1
        rw [sum_fin_val k] at h1
        omega
      let S0' : SubFin n k := ⟨(K.1.erase (Fin.last n)).attach.image fun x => ⟨x.1.1, by
          have := x.1.2; have : x.1.1 ≠ n := fun h => (Finset.mem_erase.mp x.2).1 (Fin.ext h); omega⟩, by
        have := congrArg Finset.card (huncast (K.1.erase (Fin.last n)) (Finset.notMem_erase _ _)).1
        rw [Finset.card_map, Finset.card_erase_of_mem hmem, K.2] at this; omega⟩
      have hge0 := sum_subFin_ge S0'
      rw [← pow_add]
      congr 1
      change degSubFin K = (n - k) + degSubFin S0'
      simp only [degSubFin, Nat.add_sub_cancel]
      have hsum' : ∑ x ∈ K.1, x.1 = n + ∑ x ∈ S0'.1, x.1 := hsum
      omega

lemma qBinom_pascal_bot (n k : ℕ) :
    qBinom (n + 1) (k + 1) = qBinom n k + Polynomial.X ^ (k + 1) * qBinom n (k + 1) := by
  unfold qBinom
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun K : SubFin (n + 1) (k + 1) => (0 : Fin (n + 1)) ∈ K.1),
    Finset.mul_sum]
  have hunsucc : ∀ (S : Finset (Fin (n + 1))) (hnot : (0 : Fin (n + 1)) ∉ S),
      let S0 : Finset (Fin n) := S.attach.image fun x => ⟨x.1.1 - 1, by
        have hpos : 0 < x.1.1 := Fin.pos_of_ne_zero (fun h => hnot (h ▸ x.2))
        have := x.1.2; omega⟩
      S0.map (Fin.succEmb n) = S := by
    intro S hnot S0
    ext u; simp only [S0, Finset.mem_map, Finset.mem_image, Finset.mem_attach, Subtype.exists,
      true_and, Fin.coe_succEmb]
    constructor
    · rintro ⟨v, ⟨z, hz, hv⟩, hu⟩
      have hpos : 0 < z.1 := Fin.pos_of_ne_zero (fun h => hnot (h ▸ hz))
      have : z = u := Fin.ext (by rw [← hu, Fin.val_succ, ← congrArg Fin.val hv]; dsimp only [Fin.val_mk]; omega)
      exact this ▸ hz
    · intro hu
      have hpos : 0 < u.1 := Fin.pos_of_ne_zero (fun h => hnot (h ▸ hu))
      exact ⟨⟨u.1 - 1, by have := u.2; omega⟩, ⟨u, hu, rfl⟩, Fin.ext (by simp; omega)⟩
  congr 1
  · refine Finset.sum_bij (fun K hK =>
        let Ke := K.1.erase 0
        let S0 : Finset (Fin n) := Ke.attach.image fun x => ⟨x.1.1 - 1, by
          have hpos : 0 < x.1.1 := Fin.pos_of_ne_zero (Finset.mem_erase.mp x.2).1
          have := x.1.2; omega⟩
        have hmem : (0 : Fin (n + 1)) ∈ K.1 := (Finset.mem_filter.mp hK).2
        (⟨S0, by
          have hcard := congrArg Finset.card (hunsucc Ke (Finset.notMem_erase _ _))
          rw [Finset.card_map, Finset.card_erase_of_mem hmem, K.2, Nat.add_sub_cancel] at hcard
          exact hcard⟩ : SubFin n k))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro K₁ hK₁ K₂ hK₂ hEq
      have hm1 : (0 : Fin (n + 1)) ∈ K₁.1 := (Finset.mem_filter.mp hK₁).2
      have hm2 : (0 : Fin (n + 1)) ∈ K₂.1 := (Finset.mem_filter.mp hK₂).2
      have her : K₁.1.erase 0 = K₂.1.erase 0 := by
        rw [← hunsucc (K₁.1.erase 0) (Finset.notMem_erase _ _), ← hunsucc (K₂.1.erase 0) (Finset.notMem_erase _ _)]
        exact congrArg (fun S : SubFin n k => S.1.map (Fin.succEmb n)) hEq
      exact Subtype.ext (by rw [← Finset.insert_erase hm1, ← Finset.insert_erase hm2, her])
    · intro K' _
      have hnot0 : (0 : Fin (n + 1)) ∉ K'.1.map (Fin.succEmb n) := by simp [Fin.coe_succEmb, Fin.succ_ne_zero]
      refine ⟨⟨insert 0 (K'.1.map (Fin.succEmb n)),
        by rw [Finset.card_insert_of_notMem hnot0, Finset.card_map, K'.2]⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Subtype.ext ?_⟩
      dsimp only
      ext u; simp only [Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Finset.erase_insert hnot0, Finset.mem_map, Fin.coe_succEmb]
      constructor
      · rintro ⟨z, ⟨v, hv, hvz⟩, hzu⟩
        have : v = u := Fin.ext (by rw [← congrArg Fin.val hzu]; dsimp only [Fin.val_mk]; rw [← hvz, Fin.val_succ]; omega)
        exact this ▸ hv
      · intro hu; exact ⟨u.succ, ⟨u, hu, rfl⟩, Fin.ext (by simp)⟩
    · intro K hK
      have hmem : (0 : Fin (n + 1)) ∈ K.1 := (Finset.mem_filter.mp hK).2
      let Ke := K.1.erase 0
      let S0' : SubFin n k := ⟨Ke.attach.image fun x => ⟨x.1.1 - 1, by
          have := x.1.2; have := Fin.pos_of_ne_zero (Finset.mem_erase.mp x.2).1; omega⟩, by
        have hcard := congrArg Finset.card (hunsucc Ke (Finset.notMem_erase _ _))
        rw [Finset.card_map, Finset.card_erase_of_mem hmem, K.2, Nat.add_sub_cancel] at hcard; exact hcard⟩
      have hsum : ∑ x ∈ K.1, x.1 = (∑ x ∈ S0'.1, x.1) + k := by
        have hmap : S0'.1.map (Fin.succEmb n) = Ke := hunsucc Ke (Finset.notMem_erase _ _)
        have ha := (Finset.add_sum_erase K.1 (fun x : Fin (n + 1) => x.1) hmem).symm
        rw [Fin.val_zero, zero_add] at ha
        change ∑ x ∈ K.1, x.1 = ∑ x ∈ Ke, x.1 at ha
        rw [ha, ← hmap, Finset.sum_map]
        simp only [Fin.coe_succEmb, Fin.val_succ, Finset.sum_add_distrib, Finset.sum_const, S0'.2, smul_eq_mul, mul_one]
      have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        have h1 := sum_fin_val (k + 1)
        rw [Fin.sum_univ_castSucc] at h1
        simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel] at h1
        rw [sum_fin_val k] at h1
        omega
      congr 1; change degSubFin K = degSubFin S0'
      simp only [degSubFin, Nat.add_sub_cancel]
      omega
  · refine Finset.sum_bij (fun K hK =>
        let S0 : Finset (Fin n) := K.1.attach.image fun x => ⟨x.1.1 - 1, by
          have hpos : 0 < x.1.1 := Fin.pos_of_ne_zero (fun h => (Finset.mem_filter.mp hK).2 (h ▸ x.2))
          have := x.1.2; omega⟩
        (⟨S0, by
          have hcard := congrArg Finset.card (hunsucc K.1 (Finset.mem_filter.mp hK).2)
          rw [Finset.card_map, K.2] at hcard; exact hcard⟩ : SubFin n (k + 1)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro K₁ hK₁ K₂ hK₂ hEq
      exact Subtype.ext (by
        rw [← hunsucc K₁.1 (Finset.mem_filter.mp hK₁).2, ← hunsucc K₂.1 (Finset.mem_filter.mp hK₂).2]
        exact congrArg (fun S : SubFin n (k + 1) => S.1.map (Fin.succEmb n)) hEq)
    · intro K' _
      refine ⟨⟨K'.1.map (Fin.succEmb n), by rw [Finset.card_map, K'.2]⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.coe_succEmb, Fin.succ_ne_zero]⟩, Subtype.ext ?_⟩
      ext u; simp only [Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Finset.mem_map, Fin.coe_succEmb]
      constructor
      · rintro ⟨z, ⟨v, hv, hvz⟩, hzu⟩
        have : v = u := Fin.ext (by rw [← congrArg Fin.val hzu]; dsimp only [Fin.val_mk]; rw [← hvz, Fin.val_succ]; omega)
        exact this ▸ hv
      · intro hu; exact ⟨u.succ, ⟨u, hu, rfl⟩, Fin.ext (by simp)⟩
    · intro K hK
      let S0' : SubFin n (k + 1) := ⟨K.1.attach.image fun x => ⟨x.1.1 - 1, by
          have := x.1.2; have := Fin.pos_of_ne_zero (fun h => (Finset.mem_filter.mp hK).2 (h ▸ x.2)); omega⟩, by
        have hcard := congrArg Finset.card (hunsucc K.1 (Finset.mem_filter.mp hK).2)
        rw [Finset.card_map, K.2] at hcard; exact hcard⟩
      have hsum : ∑ x ∈ K.1, x.1 = (∑ x ∈ S0'.1, x.1) + (k + 1) := by
        have hmap : S0'.1.map (Fin.succEmb n) = K.1 := hunsucc K.1 (Finset.mem_filter.mp hK).2
        rw [← hmap, Finset.sum_map]
        simp only [Fin.coe_succEmb, Fin.val_succ, Finset.sum_add_distrib, Finset.sum_const, S0'.2, smul_eq_mul, mul_one]
      have hge0 := sum_subFin_ge S0'
      rw [← pow_add]
      congr 1; change degSubFin K = (k + 1) + degSubFin S0'
      simp only [degSubFin, Nat.add_sub_cancel] at hge0 ⊢
      omega

lemma qBinom_symm {n k : ℕ} (hk : k ≤ n) : qBinom n (n - k) = qBinom n k := by
  unfold qBinom
  let revEmb : Fin n ↪ Fin n := ⟨Fin.rev, Fin.rev_injective⟩
  refine Finset.sum_bij (fun (K : SubFin n (n - k)) _ =>
      (⟨K.1ᶜ.map revEmb, by rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, K.2]; omega⟩ : SubFin n k))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro K₁ _ K₂ _ hEq
    have h1 := congrArg Subtype.val hEq
    apply Subtype.ext; ext x
    have h2 := Finset.ext_iff.mp h1 (Fin.rev x)
    simp only [Finset.mem_map, Finset.mem_compl, revEmb, Function.Embedding.coeFn_mk] at h2
    have hiff : ∀ S : Finset (Fin n), (∃ a ∉ S, Fin.rev a = Fin.rev x) ↔ x ∉ S := fun S =>
      ⟨fun ⟨a, ha, h⟩ => Fin.rev_injective h ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩
    rw [hiff, hiff] at h2; tauto
  · intro L _
    refine ⟨⟨(L.1.map revEmb)ᶜ, by rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, L.2]⟩,
      Finset.mem_univ _, Subtype.ext ?_⟩
    dsimp only
    rw [compl_compl]
    ext x; simp only [Finset.mem_map, revEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, ⟨b, hb, hba⟩, hax⟩; rw [← hba, Fin.rev_rev] at hax; exact hax ▸ hb
    · intro hx; exact ⟨Fin.rev x, ⟨x, hx, rfl⟩, Fin.rev_rev x⟩
  · intro K _
    congr 1
    -- Prove `2 * degSubFin K = 2 * degSubFin (Kᶜ.map rev)` using `sum_fin_val`!
    have hsum_compl : ∑ x ∈ K.1, x.1 + ∑ x ∈ K.1ᶜ, x.1 = n * (n - 1) / 2 := by
      rw [← sum_fin_val n, Finset.sum_add_sum_compl]
    have hsum_rev : ∑ x ∈ K.1ᶜ.map revEmb, x.1 = ∑ x ∈ K.1ᶜ, (n - 1 - x.1) := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun x _ => by simp [revEmb, Fin.val_rev]; omega
    have hsum_sub : ∑ x ∈ K.1ᶜ, (n - 1 - x.1) + ∑ x ∈ K.1ᶜ, x.1 = k * (n - 1) := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ x ∈ K.1ᶜ, (n - 1 - x.1) + x.1 = n - 1 := fun x _ => by have := x.2; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_compl, Fintype.card_fin, K.2, smul_eq_mul]
      congr 1; omega
    have heven : ∀ m : ℕ, 2 * (m * (m - 1) / 2) = m * (m - 1) := fun m => by
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.add_sub_cancel]
        exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self m').two_dvd)
    have hge1 := sum_subFin_ge K
    have hge2 := sum_subFin_ge (⟨K.1ᶜ.map revEmb, by rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, K.2]; omega⟩ : SubFin n k)
    dsimp only at hge2
    simp only [degSubFin]
    have h2eq : 2 * ((∑ x ∈ K.1, x.1) - (n - k) * (n - k - 1) / 2) =
        2 * ((∑ x ∈ K.1ᶜ.map revEmb, x.1) - k * (k - 1) / 2) := by
      rw [Nat.mul_sub_left_distrib 2, Nat.mul_sub_left_distrib 2, heven (n - k), heven k]
      by_cases hk0 : k = 0
      · subst hk0
        have hK_u : K.1 = Finset.univ := Finset.eq_univ_of_card _ (by rw [K.2, Fintype.card_fin]; omega)
        have h1 : ∑ x ∈ K.1, x.1 = n * (n - 1) / 2 := by rw [hK_u]; exact sum_fin_val n
        have h2 : ∑ x ∈ K.1ᶜ.map revEmb, x.1 = 0 := by rw [hK_u]; simp
        rw [h1, h2, Nat.sub_zero, heven n]; simp
      · by_cases hkn : k = n
        · subst hkn
          have hK0 : K.1 = ∅ := Finset.card_eq_zero.mp (by rw [K.2]; omega)
          have hKc : K.1ᶜ = Finset.univ := by rw [hK0]; simp
          have h1 : ∑ x ∈ K.1, x.1 = 0 := by rw [hK0]; simp
          have h2 : ∑ x ∈ K.1ᶜ.map revEmb, x.1 = k * (k - 1) / 2 := by
            rw [hsum_rev, hKc]
            have h3 : ∑ x : Fin k, (k - 1 - x.1) + ∑ x : Fin k, x.1 = k * (k - 1) := by
              simpa [hKc] using hsum_sub
            have h4 : ∑ x : Fin k, x.1 = k * (k - 1) / 2 := sum_fin_val k
            have h5 := heven k
            omega
          rw [h1, h2, Nat.sub_self, heven k]; simp
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hnk1 : 1 ≤ n - k := by omega
          have hn1 : 1 ≤ n := by omega
          have hev_n := heven n
          have h2ge1 : (n - k) * (n - k - 1) ≤ 2 * ∑ x ∈ K.1, x.1 := by rw [← heven (n - k)]; omega
          have h2ge2 : k * (k - 1) ≤ 2 * ∑ x ∈ K.1ᶜ.map revEmb, x.1 := by rw [← heven k]; omega
          have hK_le : ∑ x ∈ K.1, x.1 ≤ n * (n - 1) / 2 := by omega
          have hKc_le : ∑ x ∈ K.1ᶜ, x.1 ≤ k * (n - 1) := by omega
          zify [h2ge1, h2ge2, hk, hk1, hnk1, hn1, hK_le, hKc_le] at hsum_compl hsum_rev hsum_sub hev_n ⊢
          nlinarith [hsum_compl, hsum_rev, hsum_sub, hev_n]
    omega

/-- MacMahon `q`-Catalan polynomial `C_p(q) = [2p choose p]_q - q [2p choose (p+1)]_q ∈ ℤ[X]`. -/
def qCatalan (p : ℕ) : ℤ[X] :=
  qBinom (2 * p) p - Polynomial.X * qBinom (2 * p) (p + 1)

lemma qCatalan_eval_one (p : ℕ) : (qCatalan p).eval 1 = (catalan p : ℤ) := by
  simp only [qCatalan, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, one_mul,
    qBinom_eval_one]
  cases p with
  | zero => simp [catalan_zero]
  | succ m =>
    have h1 : ballotNum (m + 1) (m + 1) = catalan (m + 1) := ballotNum_diag_eq_catalan (m + 1)
    simp only [ballotNum, le_refl, ↓reduceIte, show m + 1 + (m + 1) = 2 * (m + 1) by omega] at h1
    have hsym : Nat.choose (2 * (m + 1)) m = Nat.choose (2 * (m + 1)) (m + 1 + 1) := by
      rw [← Nat.choose_symm (by omega : m ≤ 2 * (m + 1))]; congr 1; omega
    rw [hsym] at h1
    have hle : Nat.choose (2 * (m + 1)) (m + 1 + 1) ≤ Nat.choose (2 * (m + 1)) (m + 1) := by
      have h := Nat.choose_succ_right_eq (2 * (m + 1)) (m + 1)
      rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at h; nlinarith
    omega

lemma qBinom_mul_identity {n k : ℕ} (hk : k ≤ n) :
    (1 - Polynomial.X ^ (k + 1)) * qBinom n (k + 1) = (1 - Polynomial.X ^ (n - k)) * qBinom n k := by
  have h := (qBinom_pascal_top hk).symm.trans (qBinom_pascal_bot n k)
  linear_combination h

lemma qCatalan_mul_qNum (p : ℕ) :
    (∑ i ∈ Finset.range (p + 1), Polynomial.X ^ i) * qCatalan p = qBinom (2 * p) p := by
  have hgeom : (1 - (Polynomial.X : ℤ[X])) * ∑ i ∈ Finset.range (p + 1), (Polynomial.X : ℤ[X]) ^ i =
      1 - (Polynomial.X : ℤ[X]) ^ (p + 1) := by
    simpa [mul_comm] using geom_sum_mul_neg (Polynomial.X : ℤ[X]) (p + 1)
  have hmul := qBinom_mul_identity (n := 2 * p) (k := p) (by omega)
  have hsub : 2 * p - p = p := by omega
  rw [hsub] at hmul
  have hkey : (1 - Polynomial.X) * ((∑ i ∈ Finset.range (p + 1), Polynomial.X ^ i) * qCatalan p - qBinom (2 * p) p) = 0 := by
    calc (1 - Polynomial.X) * ((∑ i ∈ Finset.range (p + 1), Polynomial.X ^ i) * qCatalan p - qBinom (2 * p) p)
        = ((1 - Polynomial.X) * ∑ i ∈ Finset.range (p + 1), Polynomial.X ^ i) * qCatalan p - (1 - Polynomial.X) * qBinom (2 * p) p := by ring
      _ = (1 - Polynomial.X ^ (p + 1)) * (qBinom (2 * p) p - Polynomial.X * qBinom (2 * p) (p + 1)) - (1 - Polynomial.X) * qBinom (2 * p) p := by rw [hgeom, qCatalan]
      _ = Polynomial.X * ((1 - Polynomial.X ^ p) * qBinom (2 * p) p - (1 - Polynomial.X ^ (p + 1)) * qBinom (2 * p) (p + 1)) := by ring
      _ = 0 := by rw [hmul, sub_self, mul_zero]
  have h1X : (1 - Polynomial.X : ℤ[X]) ≠ 0 := by
    intro h0; have := congrArg (fun P : ℤ[X] => P.coeff 0) h0; simp at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp hkey).resolve_left h1X)

/-- Exact polynomial `q`-Euler identity at `q = 2p + 1`:
`[2p+1 choose p]_q - q [2p+1 choose (p+1)]_q = (1 - q^{2p+1}) C_p(q)`. -/
lemma qEuler_poly_identity (p : ℕ) :
    qBinom (2 * p + 1) p - Polynomial.X * qBinom (2 * p + 1) (p + 1) =
      (1 - Polynomial.X ^ (2 * p + 1)) * qCatalan p := by
  have hsym : qBinom (2 * p + 1) p = qBinom (2 * p + 1) (p + 1) := by
    have h := qBinom_symm (n := 2 * p + 1) (k := p + 1) (by omega)
    simpa [show 2 * p + 1 - (p + 1) = p by omega] using h
  have hbot := qBinom_pascal_bot (2 * p) p
  have hmul := qBinom_mul_identity (n := 2 * p) (k := p) (by omega)
  have hsub : 2 * p - p = p := by omega
  rw [hsub] at hmul
  rw [hsym, hbot, qCatalan]
  have hpow : (Polynomial.X : ℤ[X]) ^ (2 * p + 1) = Polynomial.X * (Polynomial.X ^ p * Polynomial.X ^ p) := by
    rw [← pow_add, ← two_mul, pow_succ']
  have hpow1 : (Polynomial.X : ℤ[X]) ^ (p + 1) = Polynomial.X * Polynomial.X ^ p := by rw [pow_succ']
  linear_combination (Polynomial.X * (1 + Polynomial.X ^ p)) * hmul +
    (qBinom (2 * p) p - Polynomial.X * qBinom (2 * p) (p + 1)) * (-hpow) +
    ((Polynomial.X - Polynomial.X ^ 2) * qBinom (2 * p) (p + 1) -
      Polynomial.X * (1 + Polynomial.X ^ p) * qBinom (2 * p) (p + 1)) * hpow1

/-- **Theorem 3.12(2a) (Exact nilpotent `q`-Euler identity at `Ω(t) = t^{2p + 1}`).** -/
theorem theorem_3_12_qEuler_nilpotent {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    (Module.finrank ℂ (LinearMap.ker (TtildeModDeg (2 * p + 1) p d hp)) : ℤ) -
      (Module.finrank ℂ ((extModShiftSubmodule (2 * p + 1) (p + 1) d) ⧸
        LinearMap.range (TtildeModDeg (2 * p + 1) p d hp)) : ℤ) =
    ((1 - Polynomial.X ^ (2 * p + 1)) * qCatalan p).coeff d := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (TtildeModDeg (2 * p + 1) p d hp)
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range (TtildeModDeg (2 * p + 1) p d hp))
  have hdom := finrank_extModDegSubmodule (2 * p + 1) p d
  have hcod := finrank_extModShiftSubmodule (2 * p + 1) (p + 1) d
  have hcoeff_dom : (qBinom (2 * p + 1) p).coeff d = (Module.finrank ℂ (extModDegSubmodule (2 * p + 1) p d) : ℤ) := by
    rw [hdom, qBinom_coeff]
  have hcoeff_cod : (Polynomial.X * qBinom (2 * p + 1) (p + 1)).coeff d =
      (Module.finrank ℂ (extModShiftSubmodule (2 * p + 1) (p + 1) d) : ℤ) := by
    rw [hcod]
    cases d with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero]
      have hemp : (Finset.univ : Finset (SubFin (2 * p + 1) (p + 1))).filter (fun K => degSubFin K + 1 = 0) = ∅ := by
        ext K; simp
      rw [hemp, Finset.card_empty, Nat.cast_zero]
    | succ d' =>
      rw [Polynomial.coeff_X_mul, qBinom_coeff]
      congr 2; ext K; simp
  rw [← qEuler_poly_identity p, Polynomial.coeff_sub, hcoeff_dom, hcoeff_cod]
  omega

/-- Auxiliary divisibility for `qBinom` stabilization: for `n ≥ 2r`, shifting `n → n + 1` changes
`[n choose r]_q - q [n choose (r+1)]_q` by a multiple of `q^{n + 1}`. -/
private lemma qBinom_step_diff_dvd {r n : ℕ} (hr : 1 ≤ r) (hn : 2 * r ≤ n) :
    Polynomial.X ^ (n + 1) ∣
      (qBinom (n + 1) r - Polynomial.X * qBinom (n + 1) (r + 1)) -
      (qBinom n r - Polynomial.X * qBinom n (r + 1)) := by
  have htop1 : qBinom (n + 1) r = qBinom n r + Polynomial.X ^ (n + 1 - r) * qBinom n (r - 1) := by
    cases r with
    | zero => omega
    | succ r' =>
      simpa [Nat.add_sub_cancel] using qBinom_pascal_top (n := n) (k := r') (by omega)
  have htop2 := qBinom_pascal_top (n := n) (k := r) (by omega)
  have hdiff : (qBinom (n + 1) r - Polynomial.X * qBinom (n + 1) (r + 1)) -
      (qBinom n r - Polynomial.X * qBinom n (r + 1)) =
      Polynomial.X ^ (n + 1 - r) * (qBinom n (r - 1) - qBinom n r) := by
    rw [htop1, htop2]
    have hexp : (Polynomial.X : ℤ[X]) * Polynomial.X ^ (n - r) = Polynomial.X ^ (n + 1 - r) := by
      rw [← pow_succ']; congr 1; omega
    linear_combination -qBinom n r * hexp
  rw [hdiff]
  have hdvd_r : Polynomial.X ^ r ∣ qBinom n (r - 1) - qBinom n r := by
    cases n with
    | zero => omega
    | succ m =>
      cases r with
      | zero => omega
      | succ r' =>
        simp only [Nat.add_sub_cancel]
        cases r' with
        | zero =>
          have h0 : qBinom (m + 1) 0 = qBinom m 0 := by rw [qBinom_zero_right, qBinom_zero_right]
          rw [h0, qBinom_pascal_bot m 0]
          exact ⟨-qBinom m 1, by ring⟩
        | succ k =>
          have ht := qBinom_pascal_top (n := m) (k := k) (by omega)
          have hb := qBinom_pascal_bot m (k + 1)
          rw [ht, hb]
          have hge : k + 2 ≤ m - k := by omega
          have h1 : (Polynomial.X : ℤ[X]) ^ (k + 2) ∣ Polynomial.X ^ (m - k) := pow_dvd_pow (Polynomial.X : ℤ[X]) hge
          obtain ⟨q1, hq1⟩ := h1
          exact ⟨q1 * qBinom m k - qBinom m (k + 2), by rw [hq1]; ring⟩
  obtain ⟨Q, hQ⟩ := hdvd_r
  refine ⟨Q, ?_⟩
  rw [hQ, ← mul_assoc, ← pow_add]
  congr 2; omega

/-- **Theorem 3.12(2b) (Unconditional low-degree `q`-Catalan lower bound for `0 ≤ d ≤ 2r`).** -/
theorem theorem_3_12_low_deg_bound {r d : ℕ} (hr : 1 ≤ r) (hd : d ≤ 2 * r) :
    (qCatalan r).coeff d ≤ (Module.finrank ℂ (LinearMap.ker (TtildeDeg r d hr)) : ℤ) := by
  -- Step 1: `(qBinom (3 * r) r - X * qBinom (3 * r) (r + 1)).coeff d = (qCatalan r).coeff d` for `d ≤ 2 * r`.
  have hstab : ∀ j : ℕ,
      (qBinom (2 * r + j) r - Polynomial.X * qBinom (2 * r + j) (r + 1)).coeff d = (qCatalan r).coeff d := by
    intro j
    induction j with
    | zero => simp [qCatalan]
    | succ j ih =>
      obtain ⟨Q, hQ⟩ := qBinom_step_diff_dvd hr (n := 2 * r + j) (by omega)
      have h0 : ((qBinom (2 * r + j + 1) r - Polynomial.X * qBinom (2 * r + j + 1) (r + 1)) -
          (qBinom (2 * r + j) r - Polynomial.X * qBinom (2 * r + j) (r + 1))).coeff d = 0 := by
        rw [hQ, Polynomial.coeff_X_pow_mul']
        exact if_neg (by omega)
      rw [Polynomial.coeff_sub, sub_eq_zero] at h0
      exact h0.trans ih
  have h3r := hstab r
  rw [show 2 * r + r = 3 * r by omega] at h3r
  -- Step 2: For `d ≤ 2 * r`, `subNatDegFinset r d` bijects with `{K : SubFin (3*r) r | degSubFin K = d}`
  -- and `subNatShiftFinset (r + 1) d` bijects with `{K : SubFin (3*r) (r + 1) | degSubFin K + 1 = d}`.
  have hcard_dom : (subNatDegFinset r d).card =
      ((Finset.univ : Finset (SubFin (3 * r) r)).filter fun K => degSubFin K = d).card := by
    refine Finset.card_bij (fun S hS =>
        let Kset : Finset (Fin (3 * r)) := S.1.attach.image fun x =>
          ⟨x.1, lt_of_lt_of_le (mem_subNat_lt_deg_add S x.2) (by rw [(mem_subNatDegFinset S).mp hS]; omega)⟩
        have hmap : Kset.map Fin.valEmbedding = S.1 := by
          ext u; simp only [Kset, Finset.mem_map, Finset.mem_image, Finset.mem_attach, Subtype.exists,
            true_and, Fin.valEmbedding_apply]
          constructor
          · rintro ⟨v, ⟨z, hz, hv⟩, h⟩; have hzu : z = u := (by rw [← h, ← hv]); exact hzu ▸ hz
          · intro hu; exact ⟨⟨u, lt_of_lt_of_le (mem_subNat_lt_deg_add S hu) (by rw [(mem_subNatDegFinset S).mp hS]; omega)⟩, ⟨u, hu, rfl⟩, rfl⟩
        (⟨Kset, by have := congrArg Finset.card hmap; rw [Finset.card_map, S.2] at this; exact this⟩ : SubFin (3 * r) r))
      ?_ ?_ ?_
    · intro S hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hdeg := (mem_subNatDegFinset S).mp hS
      conv_rhs => rw [← hdeg]
      rw [← degSubNat_map_val]
      congr 1; apply Subtype.ext
      ext u; simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨v, ⟨z, hz, hv⟩, h⟩; have hzu : z = u := (by rw [← h, ← hv]); exact hzu ▸ hz
      · intro hu; exact ⟨⟨u, lt_of_lt_of_le (mem_subNat_lt_deg_add S hu) (by rw [hdeg]; omega)⟩, ⟨u, hu, rfl⟩, rfl⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 : ∀ (S : SubNat r) (hS : S ∈ subNatDegFinset r d),
          (S.1.attach.image fun x => (⟨x.1, lt_of_lt_of_le (mem_subNat_lt_deg_add S x.2) (by rw [(mem_subNatDegFinset S).mp hS]; omega)⟩ : Fin (3 * r))).map Fin.valEmbedding = S.1 := by
        intro S hS; ext u; simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Fin.valEmbedding_apply]
        constructor
        · rintro ⟨v, ⟨z, hz, hv⟩, h⟩; have hzu : z = u := (by rw [← h, ← hv]); exact hzu ▸ hz
        · intro hu; exact ⟨⟨u, lt_of_lt_of_le (mem_subNat_lt_deg_add S hu) (by rw [(mem_subNatDegFinset S).mp hS]; omega)⟩, ⟨u, hu, rfl⟩, rfl⟩
      exact Subtype.ext (by rw [← h1 S₁ hS₁, ← h1 S₂ hS₂]; exact congrArg (fun K : SubFin (3 * r) r => K.1.map Fin.valEmbedding) hEq)
    · intro K hK
      let S : SubNat r := ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩
      refine ⟨S, (mem_subNatDegFinset S).mpr (by rw [degSubNat_map_val]; exact (Finset.mem_filter.mp hK).2), Subtype.ext ?_⟩
      ext u; simp only [S, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Finset.mem_map, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨z, ⟨v, hv, hvz⟩, hzu⟩
        have : v = u := Fin.ext (by rw [← congrArg Fin.val hzu]; dsimp only [Fin.val_mk]; exact hvz)
        exact this ▸ hv
      · intro hu; exact ⟨u.1, ⟨u, hu, rfl⟩, Fin.ext rfl⟩
  have hcard_cod : (subNatShiftFinset (r + 1) d).card =
      ((Finset.univ : Finset (SubFin (3 * r) (r + 1))).filter fun K => degSubFin K + 1 = d).card := by
    cases d with
    | zero =>
      simp only [subNatShiftFinset, ↓reduceIte, Finset.card_empty]
      symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro K _; omega
    | succ d' =>
      simp only [subNatShiftFinset, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      refine Finset.card_bij (fun S hS =>
          let Kset : Finset (Fin (3 * r)) := S.1.attach.image fun x =>
            ⟨x.1, lt_of_lt_of_le (mem_subNat_lt_deg_add S x.2) (by rw [(mem_subNatDegFinset S).mp hS]; omega)⟩
          have hmap : Kset.map Fin.valEmbedding = S.1 := by
            ext u; simp only [Kset, Finset.mem_map, Finset.mem_image, Finset.mem_attach, Subtype.exists,
              true_and, Fin.valEmbedding_apply]
            constructor
            · rintro ⟨v, ⟨z, hz, hv⟩, h⟩; have hzu : z = u := (by rw [← h, ← hv]); exact hzu ▸ hz
            · intro hu; exact ⟨⟨u, lt_of_lt_of_le (mem_subNat_lt_deg_add S hu) (by rw [(mem_subNatDegFinset S).mp hS]; omega)⟩, ⟨u, hu, rfl⟩, rfl⟩
          (⟨Kset, by have := congrArg Finset.card hmap; rw [Finset.card_map, S.2] at this; exact this⟩ : SubFin (3 * r) (r + 1)))
        ?_ ?_ ?_
      · intro S hS
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hdeg := (mem_subNatDegFinset S).mp hS
        have heq : degSubFin (⟨S.1.attach.image fun x => ⟨x.1, lt_of_lt_of_le (mem_subNat_lt_deg_add S x.2) (by rw [hdeg]; omega)⟩,
            by rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)), Finset.card_attach, S.2]⟩ : SubFin (3 * r) (r + 1)) = degSubNat S := by
          rw [← degSubNat_map_val]; congr 1; apply Subtype.ext
          ext u; simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Fin.valEmbedding_apply]
          constructor
          · rintro ⟨v, ⟨z, hz, hv⟩, h⟩; have hzu : z = u := (by rw [← h, ← hv]); exact hzu ▸ hz
          · intro hu; exact ⟨⟨u, lt_of_lt_of_le (mem_subNat_lt_deg_add S hu) (by rw [hdeg]; omega)⟩, ⟨u, hu, rfl⟩, rfl⟩
        rw [heq, hdeg]
      · intro S₁ hS₁ S₂ hS₂ hEq
        have h1 : ∀ (S : SubNat (r + 1)) (hS : S ∈ subNatDegFinset (r + 1) d'),
            (S.1.attach.image fun x => (⟨x.1, lt_of_lt_of_le (mem_subNat_lt_deg_add S x.2) (by rw [(mem_subNatDegFinset S).mp hS]; omega)⟩ : Fin (3 * r))).map Fin.valEmbedding = S.1 := by
          intro S hS; ext u; simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Fin.valEmbedding_apply]
          constructor
          · rintro ⟨v, ⟨z, hz, hv⟩, h⟩; have hzu : z = u := (by rw [← h, ← hv]); exact hzu ▸ hz
          · intro hu; exact ⟨⟨u, lt_of_lt_of_le (mem_subNat_lt_deg_add S hu) (by rw [(mem_subNatDegFinset S).mp hS]; omega)⟩, ⟨u, hu, rfl⟩, rfl⟩
        exact Subtype.ext (by rw [← h1 S₁ hS₁, ← h1 S₂ hS₂]; exact congrArg (fun K : SubFin (3 * r) (r + 1) => K.1.map Fin.valEmbedding) hEq)
      · intro K hK
        let S : SubNat (r + 1) := ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩
        refine ⟨S, (mem_subNatDegFinset S).mpr (by rw [degSubNat_map_val]; have := (Finset.mem_filter.mp hK).2; omega), Subtype.ext ?_⟩
        ext u; simp only [S, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Finset.mem_map, Fin.valEmbedding_apply]
        constructor
        · rintro ⟨z, ⟨v, hv, hvz⟩, hzu⟩
          have : v = u := Fin.ext (by rw [← congrArg Fin.val hzu]; dsimp only [Fin.val_mk]; exact hvz)
          exact this ▸ hv
        · intro hu; exact ⟨u.1, ⟨u, hu, rfl⟩, Fin.ext rfl⟩
  -- Step 3: Rank-nullity on `TtildeDeg r d hr`!
  haveI : FiniteDimensional ℂ (extDegSubmodule r d) := (extDegEquiv r d).symm.finiteDimensional
  haveI : FiniteDimensional ℂ (extShiftSubmodule (r + 1) d) := (extShiftEquiv (r + 1) d).symm.finiteDimensional
  have hrn := LinearMap.finrank_range_add_finrank_ker (TtildeDeg r d hr)
  have hle_cod : Module.finrank ℂ (LinearMap.range (TtildeDeg r d hr)) ≤
      Module.finrank ℂ (extShiftSubmodule (r + 1) d) := Submodule.finrank_le _
  rw [finrank_extDegSubmodule, hcard_dom] at hrn
  rw [finrank_extShiftSubmodule, hcard_cod] at hle_cod
  have hcod_eq : (Polynomial.X * qBinom (3 * r) (r + 1)).coeff d =
      (((Finset.univ : Finset (SubFin (3 * r) (r + 1))).filter fun K => degSubFin K + 1 = d).card : ℤ) := by
    cases d with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero]
      have hemp : (Finset.univ : Finset (SubFin (3 * r) (r + 1))).filter (fun K => degSubFin K + 1 = 0) = ∅ := by
        ext K; simp
      rw [hemp, Finset.card_empty, Nat.cast_zero]
    | succ d' =>
      rw [Polynomial.coeff_X_mul, qBinom_coeff]; congr 2; ext K; simp
  rw [← h3r, Polynomial.coeff_sub, qBinom_coeff, hcod_eq]
  omega

/-- Over an infinite field (`ℂ`), every nonzero multivariate polynomial has a nonvanishing evaluation point. -/
lemma mvPoly_exists_eval_ne_zero {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0) :
    ∃ α : Fin n → ℂ, MvPolynomial.eval α P ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    intro h0
    apply hP
    have hconst : P = MvPolynomial.C (MvPolynomial.eval Fin.elim0 P) := by
      have heq := (MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)).symm_apply_apply P
      simpa [MvPolynomial.isEmptyRingEquiv] using heq.symm
    rw [hconst, h0, map_zero]
  | succ n ih =>
    let Q : (MvPolynomial (Fin n) ℂ)[X] := MvPolynomial.finSuccEquiv ℂ n P
    have hQ : Q ≠ 0 := fun h => hP ((MvPolynomial.finSuccEquiv ℂ n).injective (by simpa [Q] using h))
    have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    obtain ⟨β, hβ⟩ := ih Q.leadingCoeff hlc
    let R : ℂ[X] := Q.map (MvPolynomial.eval β)
    have hR : R ≠ 0 := by
      intro h0
      have hcf := congrArg (fun f : ℂ[X] => f.coeff Q.natDegree) h0
      simp only [R, Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at hcf
      exact hβ hcf
    have hex : ∃ x : ℂ, R.eval x ≠ 0 := by
      by_contra hall; push_neg at hall
      have hsub : Set.univ ⊆ (R.roots.toFinset : Set ℂ) := fun x _ => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR, Polynomial.IsRoot]; exact hall x
      exact Set.infinite_univ (Set.Finite.subset (Finset.finite_toSet _) hsub)
    obtain ⟨x, hx⟩ := hex
    refine ⟨Fin.cons x β, ?_⟩
    have hev : MvPolynomial.eval (Fin.cons x β) P = R.eval x := by
      simpa [R, Q] using MvPolynomial.eval_eq_eval_mv_eval' β x P
    rw [hev]; exact hx

/-- Disjoint-block evaluation determinant of `m` linearly independent `r`-variable polynomials is nonzero. -/
private lemma disjoint_block_det_ne_zero {q r : ℕ} :
    ∀ {m : ℕ} (K : Fin m → SubFin q r),
      (∀ i j : Fin m, i ≠ j → Disjoint (K i).1 (K j).1) →
      ∀ (g : Fin m → MvPolynomial (Fin r) ℂ),
        LinearIndependent ℂ g →
        (Matrix.of fun i j : Fin m => MvPolynomial.rename ((K i).1.orderEmbOfFin (K i).2) (g j)).det ≠ 0 := by
  intro m
  induction m with
  | zero => intro _ _ _ _; simp
  | succ m ih =>
    intro K hdisj g hg hdet0
    -- Expand `det` along the last row `Fin.last m`!
    -- For every `j`, the `(last, j)` cofactor uses ONLY variables in `⋃ i < m, K i`, disjoint from `K (last m)`!
    let K' : Fin m → SubFin q r := fun i => K i.castSucc
    have hdisj' : ∀ i j : Fin m, i ≠ j → Disjoint (K' i).1 (K' j).1 := fun i j hij =>
      hdisj i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective m h))
    let g' : Fin m → MvPolynomial (Fin r) ℂ := fun j => g j.castSucc
    have hg' : LinearIndependent ℂ g' := hg.comp Fin.castSucc (Fin.castSucc_injective m)
    -- By induction hypothesis, the `(last, last)` minor `M_last` is nonzero!
    have hMlast : (Matrix.of fun i j : Fin m => MvPolynomial.rename ((K' i).1.orderEmbOfFin (K' i).2) (g' j)).det ≠ 0 :=
      ih K' hdisj' g' hg'
    obtain ⟨β, hβ⟩ := mvPoly_exists_eval_ne_zero _ hMlast
    -- Specialize the variables OUTSIDE `K (Fin.last m)` to `β`, while keeping variables INSIDE `K (Fin.last m)` as free `Fin r` variables!
    let embL := (K (Fin.last m)).1.orderEmbOfFin (K (Fin.last m)).2
    let φ : Fin q → MvPolynomial (Fin r) ℂ := fun u =>
      if hu : u ∈ (K (Fin.last m)).1 then
        MvPolynomial.X (Classical.choose (show ∃ t : Fin r, embL t = u from by
          rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hu))
      else MvPolynomial.C (β u)
    let evφ : MvPolynomial (Fin q) ℂ →+* MvPolynomial (Fin r) ℂ := MvPolynomial.eval₂Hom MvPolynomial.C φ
    -- On row `i.castSucc`, `evφ (rename (K i.castSucc) (g j)) = C (eval β (rename (K i.castSucc) (g j)))`!
    have hrow_prev : ∀ (i : Fin m) (j : Fin (m + 1)),
        evφ (MvPolynomial.rename ((K i.castSucc).1.orderEmbOfFin (K i.castSucc).2) (g j)) =
          MvPolynomial.C (MvPolynomial.eval β (MvPolynomial.rename ((K i.castSucc).1.orderEmbOfFin (K i.castSucc).2) (g j))) := by
      intro i j
      have hcomp : evφ.comp (MvPolynomial.rename ((K i.castSucc).1.orderEmbOfFin (K i.castSucc).2)).toRingHom =
          MvPolynomial.C.comp ((MvPolynomial.eval β).comp (MvPolynomial.rename ((K i.castSucc).1.orderEmbOfFin (K i.castSucc).2)).toRingHom) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [evφ]
        · intro t
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X,
            evφ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, φ]
          have hnot : (K i.castSucc).1.orderEmbOfFin (K i.castSucc).2 t ∉ (K (Fin.last m)).1 :=
            Finset.disjoint_left.mp (hdisj i.castSucc (Fin.last m) (Fin.castSucc_ne_last i))
              (Finset.orderEmbOfFin_mem _ _ t)
          simp [hnot]
      exact congrFun (congrArg DFunLike.coe hcomp) (g j)
    -- On row `Fin.last m`, `evφ (rename embL (g j)) = g j`!
    have hrow_last : ∀ j : Fin (m + 1),
        evφ (MvPolynomial.rename embL (g j)) = g j := by
      intro j
      have hcomp : evφ.comp (MvPolynomial.rename embL).toRingHom = RingHom.id (MvPolynomial (Fin r) ℂ) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [evφ]
        · intro t
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X,
            evφ, MvPolynomial.eval₂Hom_X', RingHom.id_apply, φ]
          have hmem : embL t ∈ (K (Fin.last m)).1 := Finset.orderEmbOfFin_mem _ _ t
          rw [dif_pos hmem]
          congr 1
          exact embL.injective (Classical.choose_spec (show ∃ s : Fin r, embL s = embL t from ⟨t, rfl⟩))
      exact congrFun (congrArg DFunLike.coe hcomp) (g j)
    -- Apply `evφ` to `det = 0`, expand along the last row (`Matrix.det_succ_row`), and get a nontrivial `ℂ`-linear relation on `g`!
    have hev0 : evφ (Matrix.of fun i j : Fin (m + 1) => MvPolynomial.rename ((K i).1.orderEmbOfFin (K i).2) (g j)).det = 0 := by
      rw [hdet0, map_zero]
    rw [RingHom.map_det] at hev0
    let Mφ := evφ.mapMatrix (Matrix.of fun i j : Fin (m + 1) => MvPolynomial.rename ((K i).1.orderEmbOfFin (K i).2) (g j))
    rw [Matrix.det_succ_row Mφ (Fin.last m)] at hev0
    -- Each `(Fin.last m, j)` minor of `Mφ` is `C (c_j)` with `c_{last} = eval β (det M_last) ≠ 0`!
    let c : Fin (m + 1) → ℂ := fun j =>
      (-1 : ℂ) ^ ((Fin.last m : Fin (m + 1)).1 + j.1) *
        (Matrix.of fun i u : Fin m =>
          MvPolynomial.eval β (MvPolynomial.rename ((K i.castSucc).1.orderEmbOfFin (K i.castSucc).2) (g (j.succAbove u)))).det
    have hsum_rel : ∑ j : Fin (m + 1), c j • g j = 0 := by
      rw [← hev0]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hM_last : Mφ (Fin.last m) j = g j := by
        simpa [Mφ, RingHom.mapMatrix_apply, Matrix.map_apply] using hrow_last j
      have hsub : Mφ.submatrix (Fin.last m).succAbove j.succAbove =
          (MvPolynomial.C : ℂ →+* MvPolynomial (Fin r) ℂ).mapMatrix
            (Matrix.of fun i u : Fin m =>
              MvPolynomial.eval β (MvPolynomial.rename ((K i.castSucc).1.orderEmbOfFin (K i.castSucc).2) (g (j.succAbove u)))) := by
        apply Matrix.ext; intro i u
        simp only [Mφ, Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
          Fin.succAbove_last]
        exact hrow_prev i (j.succAbove u)
      rw [hM_last, hsub, ← RingHom.map_det]
      simp only [c, MvPolynomial.smul_eq_C_mul, map_mul, map_pow, map_neg, map_one]
      ring
    have hc_last : c (Fin.last m) ≠ 0 := by
      simp only [c, Fin.succAbove_last]
      refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
      have hdet_ev : (Matrix.of fun i u : Fin m =>
            MvPolynomial.eval β (MvPolynomial.rename ((K i.castSucc).1.orderEmbOfFin (K i.castSucc).2) (g u.castSucc))).det =
          MvPolynomial.eval β (Matrix.of fun i u : Fin m =>
            MvPolynomial.rename ((K' i).1.orderEmbOfFin (K' i).2) (g' u)).det := by
        rw [RingHom.map_det]; rfl
      rw [hdet_ev]; exact hβ
    exact hc_last (Fintype.linearIndependent_iff.mp hg c hsum_rel (Fin.last m))

/-- **Theorem 3.12(2c) (Universal global ceiling `dim_ℂ ker(T̃_r) ≤ C_r` and `dim_ℂ K_r ≤ C_r` for all `r ≥ 1`).** -/
theorem theorem_3_12_global_ceiling {r : ℕ} (hr : 1 ≤ r) :
    FiniteDimensional ℂ (LinearMap.ker (Ttilde r)) ∧
    Module.finrank ℂ (LinearMap.ker (Ttilde r)) ≤ catalan r := by
  -- Show no `catalan r + 1` elements of `ker (Ttilde r)` can be linearly independent!
  have hno : ∀ (s : Fin (catalan r + 1) → LinearMap.ker (Ttilde r)), ¬ LinearIndependent ℂ s := by
    intro s hs
    let m := catalan r + 1
    let q := max (2 * r + 1) (m * r)
    let p := q - r - 1
    have hp : 1 ≤ p := by omega
    have hqr : p + 2 ≤ q := by omega
    have hrp : q - p - 1 ≤ p := by omega
    have hqpr : p + r + 1 = q := by omega
    -- 1. Generic upper bound polynomial `P₁` from Theorem 3.11(1).
    obtain ⟨P₁, hP₁_ne, hP₁⟩ := theorem_3_11_generic_upper false (q := q) (p := p) hp hqr hrp
    -- 2. Disjoint blocks `K_0, ..., K_{m-1}` in `Fin q` and nonzero determinant polynomial `P₂`.
    have hmr : m * r ≤ q := le_max_right _ _
    let K : Fin m → SubFin q r := fun i =>
      ⟨(Finset.range r).attach.image fun t => ⟨i.1 * r + t.1, by
        have ht := Finset.mem_range.mp t.2
        have hi := i.2
        have : (i.1 + 1) * r ≤ m * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hi)
        nlinarith⟩, by
        rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
          have := congrArg Fin.val h; dsimp only at this; omega)), Finset.card_attach, Finset.card_range]⟩
    have hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (K i).1 (K j).1 := fun i j hij =>
      Finset.disjoint_left.mpr fun u hu1 hu2 => by
        simp only [K, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Finset.mem_range] at hu1 hu2
        obtain ⟨t₁, ht₁, h1⟩ := hu1
        obtain ⟨t₂, ht₂, h2⟩ := hu2
        have heq : i.1 * r + t₁ = j.1 * r + t₂ := by
          have := congrArg Fin.val (h1.trans h2.symm); simpa using this
        have hij' : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hij' with hlt | hgt
        · have : (i.1 + 1) * r ≤ j.1 * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hlt)
          nlinarith
        · have : (j.1 + 1) * r ≤ i.1 * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hgt)
          nlinarith
    let g : Fin m → MvPolynomial (Fin r) ℂ := fun j => altPoly r (s j).1
    have hg_li : LinearIndependent ℂ g := by
      have hsub_li : LinearIndependent ℂ (fun j => (s j).1) :=
        hs.map' (LinearMap.ker (Ttilde r)).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
      exact hsub_li.map' (altPoly r) (LinearMap.ker_eq_bot.mpr (altPoly_injective r))
    let G : Matrix (Fin m) (Fin m) (MvPolynomial (Fin q) ℂ) :=
      Matrix.of fun i j => MvPolynomial.rename ((K i).1.orderEmbOfFin (K i).2) (g j)
    have hP₂_ne : G.det ≠ 0 := disjoint_block_det_ne_zero K hdisj g hg_li
    have hV_ne : vandermondePoly q ≠ 0 := by
      intro h0
      have hα0 : Function.Injective (fun a : Fin q => (a.1 : ℂ)) := fun a b h => Fin.ext (by dsimp only at h; exact_mod_cast h)
      have := vandermondePoly_eval_ne_zero hα0
      rw [h0, map_zero] at this; exact this rfl
    have hP_ne : P₁ * G.det * vandermondePoly q ≠ 0 := mul_ne_zero (mul_ne_zero hP₁_ne hP₂_ne) hV_ne
    obtain ⟨α, hαP⟩ := mvPoly_exists_eval_ne_zero _ hP_ne
    simp only [map_mul] at hαP
    have hαP1 : MvPolynomial.eval α P₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hαP)
    have hαG : MvPolynomial.eval α G.det ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hαP)
    have hαV : MvPolynomial.eval α (vandermondePoly q) ≠ 0 := right_ne_zero_of_mul hαP
    have hα_inj : Function.Injective α := by
      intro a b hab
      by_contra hne
      apply hαV
      simp only [vandermondePoly, map_prod]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt⟩)
          (by simp [hab])
      · refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hgt⟩)
          (by simp [hab])
    -- 3. `evalExt q r α (s 0), ..., evalExt q r α (s (m - 1))` are linearly independent in `ker (complementOp q r α)`!
    have hev_ker : ∀ j : Fin m, evalExt q r α (s j).1 ∈ LinearMap.ker (complementOp q r α).mulVecLin := fun j => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← evalExt_Ttilde hr hα_inj (s j).1]
      have h0 : Ttilde r (s j).1 = 0 := (s j).2
      rw [h0, map_zero]
    have hev_li : LinearIndependent ℂ (fun j : Fin m =>
        (⟨evalExt q r α (s j).1, hev_ker j⟩ : LinearMap.ker (complementOp q r α).mulVecLin)) := by
      rw [Fintype.linearIndependent_iff]
      intro v hv
      -- Extract the `m × m` matrix `A i j = evalExt q r α (s j).1 (K i)`:
      let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => evalExt q r α (s j).1 (K i)
      have hAv : A.mulVec v = 0 := by
        ext i
        have hi := congrFun (congrArg Subtype.val hv) (K i)
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Submodule.coe_zero, Pi.zero_apply] at hi
        simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hi
      have hA_det : A.det ≠ 0 := by
        have hfac : A = Matrix.diagonal (fun i : Fin m => (subsetVandermonde α (K i).1)⁻¹) *
            (MvPolynomial.eval α).mapMatrix G := by
          ext i j
          simp only [A, Matrix.of_apply, Matrix.diagonal_mul, RingHom.mapMatrix_apply, Matrix.map_apply, G, evalExt,
            LinearMap.coe_mk, AddHom.coe_mk, g, MvPolynomial.eval_rename, div_eq_inv_mul]
        rw [hfac, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det]
        refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (subsetVandermonde_ne_zero hα_inj (K i).1)) ?_
        exact hαG
      exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hA_det hAv) i
    -- 4. Compare `m = catalan r + 1 ≤ finrank ker (complementOp q r α) = finrank ker Lᵀ ≤ catalan r`!
    have hle1 : m ≤ Module.finrank ℂ (LinearMap.ker (complementOp q r α).mulVecLin) := by
      have := hev_li.fintype_card_le_finrank; simpa using this
    have hco_eq : Module.finrank ℂ (LinearMap.ker (complementOp q r α).mulVecLin) =
        Module.finrank ℂ (LinearMap.ker (logDerivMat false q p α)ᵀ.mulVecLin) := by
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
      have hmat : ∀ M K, complementOp q r α M K = (logDerivMat false q p α)ᵀ (eR M) (eC K) :=
        complementOp_eq_transpose_logDeriv hqpr α
      let eKer : LinearMap.ker (complementOp q r α).mulVecLin ≃ₗ[ℂ]
          LinearMap.ker (logDerivMat false q p α)ᵀ.mulVecLin :=
        { toFun := fun ⟨v, hv⟩ => ⟨v ∘ eC.symm, by
            rw [LinearMap.mem_ker]; ext I
            have h0 := congrFun hv (eR.symm I)
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, Function.comp_apply] at h0 ⊢
            rw [← h0, ← Equiv.sum_comp eC]
            refine Finset.sum_congr rfl fun K _ => by rw [hmat, eR.apply_symm_apply, eC.symm_apply_apply]⟩
          invFun := fun ⟨w, hw⟩ => ⟨w ∘ eC, by
            rw [LinearMap.mem_ker]; ext M
            have h0 := congrFun hw (eR M)
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, Function.comp_apply] at h0 ⊢
            rw [← h0, ← Equiv.sum_comp eC]
            refine Finset.sum_congr rfl fun K _ => by rw [hmat]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun K => by simp)
          right_inv := fun ⟨w, _⟩ => Subtype.ext (funext fun J => by simp) }
      exact LinearEquiv.finrank_eq eKer
    have hle2 : Module.finrank ℂ (LinearMap.ker (logDerivMat false q p α)ᵀ.mulVecLin) ≤ catalan r := by
      have h := hP₁ α hα_inj hαP1
      simpa [show q - p - 1 = r by omega] using h
    omega
  -- Deduce `FiniteDimensional` and `finrank ≤ catalan r` from `hno` via `Module.Basis.ofVectorSpace`!
  let B := Module.Basis.ofVectorSpace ℂ (LinearMap.ker (Ttilde r))
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.ker (Ttilde r))) := by
    by_contra hinf
    haveI : Infinite (Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.ker (Ttilde r))) := not_finite_iff_infinite.mp hinf
    let emb : Fin (catalan r + 1) ↪ Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.ker (Ttilde r)) :=
      (⟨Fin.val, Fin.val_injective⟩ : Fin (catalan r + 1) ↪ ℕ).trans (Infinite.natEmbedding _)
    exact hno (B ∘ emb) (B.linearIndependent.comp emb emb.injective)
  haveI : Fintype (Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.ker (Ttilde r))) := Fintype.ofFinite _
  haveI : FiniteDimensional ℂ (LinearMap.ker (Ttilde r)) := B.finiteDimensional_of_finite
  refine ⟨inferInstance, ?_⟩
  by_contra hgt
  push_neg at hgt
  have hcard : catalan r + 1 ≤ Fintype.card (Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.ker (Ttilde r))) := by
    rw [← Module.finrank_eq_card_basis B]; omega
  let e := Fintype.equivFin (Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.ker (Ttilde r)))
  let emb : Fin (catalan r + 1) ↪ Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.ker (Ttilde r)) :=
    ⟨fun i => e.symm ⟨i.1, lt_of_lt_of_le i.2 hcard⟩, fun a b h => Fin.ext (by
      have := congrArg (fun x => (e x).1) h; simpa using this)⟩
  exact hno (B ∘ emb) (B.linearIndependent.comp emb emb.injective)

/-- Polynomial dependence of `(X^m %ₘ (X^q - t R)).coeff k` on the deformation parameter `t : ℂ`. -/
private lemma modByMonic_linear_family_poly (q : ℕ) (R : ℂ[X]) (hR : R.degree < (q : WithBot ℕ)) :
    ∀ (m : ℕ) (k : Fin q), ∃ P : ℂ[X], ∀ t : ℂ,
      ((Polynomial.X ^ m : ℂ[X]) %ₘ (Polynomial.X ^ q - Polynomial.C t * R)).coeff k.1 = P.eval t := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k
    by_cases hm : m < q
    · refine ⟨Polynomial.C (if m = k.1 then 1 else 0), fun t => ?_⟩
      have hmon : (Polynomial.X ^ q - Polynomial.C t * R).Monic := by
        apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow q)
        exact lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans (by simpa using add_le_add Polynomial.degree_C_le le_rfl))
          (by rw [Polynomial.degree_X_pow]; exact hR)
      have hdeg : (Polynomial.X ^ q - Polynomial.C t * R).degree = (q : WithBot ℕ) := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt]
        · exact Polynomial.degree_X_pow q
        · exact lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans (by simpa using add_le_add Polynomial.degree_C_le le_rfl))
            (by rw [Polynomial.degree_X_pow]; exact hR)
      rw [Polynomial.modByMonic_eq_self_iff hmon |>.mpr (by rw [hdeg, Polynomial.degree_X_pow]; exact_mod_cast hm),
        Polynomial.coeff_X_pow, Polynomial.eval_C]
      simp [eq_comm]
    · -- `m ≥ q`: `X^m = X^(m - q) * (X^q - t R) + t * (R * X^(m - q))`, where every term of `R * X^(m - q)` has degree `< m`!
      have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) k.2
      have hterms : ∀ j ∈ Finset.range q, ∃ Pj : ℂ[X], ∀ t : ℂ,
          ((Polynomial.X ^ (m - q + j) : ℂ[X]) %ₘ (Polynomial.X ^ q - Polynomial.C t * R)).coeff k.1 = Pj.eval t :=
        fun j hj => ih (m - q + j) (by have := Finset.mem_range.mp hj; omega) k
      choose Pj hPj using hterms
      refine ⟨Polynomial.X * ∑ j ∈ (Finset.range q).attach, Polynomial.C (R.coeff j.1) * Pj j.1 j.2, fun t => ?_⟩
      let Ωt := Polynomial.X ^ q - Polynomial.C t * R
      have hmon : Ωt.Monic := by
        apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow q)
        exact lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans (by simpa using add_le_add Polynomial.degree_C_le le_rfl))
          (by rw [Polynomial.degree_X_pow]; exact hR)
      have hR_sum : R = ∑ j ∈ Finset.range q, Polynomial.C (R.coeff j) * Polynomial.X ^ j := by
        have hlt : R.natDegree < q ∨ R = 0 := by
          by_cases h0 : R = 0
          · exact Or.inr h0
          · rw [Polynomial.degree_eq_natDegree h0] at hR; exact Or.inl (WithBot.coe_lt_coe.mp hR)
        rcases hlt with hlt | rfl
        · conv_lhs => rw [Polynomial.as_sum_range' R q hlt]
          exact Finset.sum_congr rfl fun j _ => (Polynomial.C_mul_X_pow_eq_monomial).symm
        · simp
      have hsplit : (Polynomial.X ^ m : ℂ[X]) = Polynomial.X ^ (m - q) * Ωt + Polynomial.C t * (Polynomial.X ^ (m - q) * R) := by
        have hmq : m - q + q = m := by omega
        simp only [Ωt]; rw [mul_sub, ← pow_add, hmq]; ring
      have hmod1 : (Polynomial.X ^ m : ℂ[X]) %ₘ Ωt = (Polynomial.C t * (Polynomial.X ^ (m - q) * R)) %ₘ Ωt := by
        rw [hsplit, Polynomial.add_modByMonic,
          Polynomial.modByMonic_eq_zero_iff_dvd hmon |>.mpr (dvd_mul_left Ωt _), zero_add]
      have hsum_mod : ∀ (s : Finset ℕ) (f : ℕ → ℂ[X]), (∑ i ∈ s, f i) %ₘ Ωt = ∑ i ∈ s, (f i %ₘ Ωt) := by
        intro s f; classical induction s using Finset.induction_on with
        | empty => simp [Polynomial.zero_modByMonic]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]
      rw [hmod1, ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic, Polynomial.coeff_smul, smul_eq_mul]
      conv_lhs => rw [hR_sum, Finset.mul_sum, hsum_mod, Polynomial.finset_sum_coeff]
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finset_sum, Polynomial.eval_C]
      congr 1
      rw [← Finset.sum_attach (Finset.range q)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : Polynomial.X ^ (m - q) * (Polynomial.C (R.coeff j.1) * Polynomial.X ^ j.1) =
          (R.coeff j.1) • (Polynomial.X ^ (m - q + j.1) : ℂ[X]) := by
        rw [Polynomial.smul_eq_C_mul, pow_add]; ring
      rw [hterm, Polynomial.smul_modByMonic, Polynomial.coeff_smul, smul_eq_mul, hPj j.1 j.2 t]

/-- Every matrix `M : Matrix α β ℂ` of rank `k` has `k` linearly independent columns. -/
private lemma matrix_exists_indep_cols' {α β : Type*} [Fintype α] [Fintype β]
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
private lemma matrix_exists_nonzero_minor' {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℂ) (k : ℕ) (hk : M.rank = k) :
    ∃ (rowS : Fin k ↪ α) (colS : Fin k ↪ β), (M.submatrix rowS colS).det ≠ 0 := by
  subst hk
  obtain ⟨colS, hcol_li⟩ := matrix_exists_indep_cols' M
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
  obtain ⟨rowS0, hrow_li0⟩ := matrix_exists_indep_cols' M1ᵀ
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

/-- If `M` has `k` linearly independent columns `colS`, then `M.submatrix id colS` has rank `k`. -/
private lemma submatrix_indep_cols_rank {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (M : Matrix α β ℂ) {k : ℕ} (cS : Fin k → β)
    (hcS_li : LinearIndependent ℂ (fun i : Fin k => fun a : α => M a (cS i))) :
    (M.submatrix id cS).rank = k := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (M.submatrix id cS).mulVecLin
  have hker : LinearMap.ker (M.submatrix id cS).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw
    have hlin : ∑ i : Fin k, w i • (fun a => M a (cS i)) = 0 := by
      ext a
      have ha := congrFun hw a
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
        Pi.zero_apply] at ha
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa [mul_comm] using ha
    exact funext fun i => Fintype.linearIndependent_iff.mp hcS_li w hlin i
  rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrn
  exact hrn

/-- If all `k × k` minors of `M` vanish, then `M.rank < k`. -/
private lemma rank_lt_of_all_minors_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℂ) (k : ℕ)
    (hminors : ∀ (rS : Fin k → α) (cS : Fin k → β), (M.submatrix rS cS).det = 0) :
    M.rank < k := by
  by_contra hge
  push_neg at hge
  obtain ⟨colAll, hcolAll_li⟩ := matrix_exists_indep_cols' M
  let idxEmb : Fin k → Fin M.rank := fun i => ⟨i.1, lt_of_lt_of_le i.2 hge⟩
  have hidx_inj : Function.Injective idxEmb := fun a b h => Fin.ext (congrArg (Fin.val : Fin M.rank → ℕ) h)
  let cS : Fin k → β := fun i => colAll (idxEmb i)
  have hcS_li : LinearIndependent ℂ (fun i : Fin k => fun a : α => M a (cS i)) :=
    hcolAll_li.comp idxEmb hidx_inj
  have hM1_rk : (M.submatrix id cS).rank = k := submatrix_indep_cols_rank M cS hcS_li
  obtain ⟨rS, cSub, hdet_ne⟩ := matrix_exists_nonzero_minor' (M.submatrix id cS) k hM1_rk
  exact hdet_ne (hminors rS (cS ∘ cSub))

/-- **Theorem 3.12(3a) (Zariski specialization from `Ω_0(t) = t^q` to every monic degree-`q` polynomial `Ω`).**
If `V ≤ ker(T̃_r)` projects injectively modulo `t^q`, then `dim V ≤ dim ker(T̃_{r, Ω})` for EVERY monic `Ω` of degree `q`. -/
theorem theorem_3_12_zariski_specialization {q r : ℕ} (hr : 1 ≤ r)
    (V : Submodule ℂ (ExtPoly r)) (hV_ker : V ≤ LinearMap.ker (Ttilde r))
    (hV_inj : Function.Injective ((extProj (Polynomial.X ^ q) q r).comp V.subtype))
    {Ω : ℂ[X]} (hΩm : Ω.Monic) (hΩd : Ω.natDegree = q) :
    Module.finrank ℂ V ≤ Module.finrank ℂ (LinearMap.ker (TtildeMod Ω q r)) := by
  classical
  -- `V` is finite-dimensional because `hV_inj` injects `V` into the finite-dimensional space `SubFin q r → ℂ`.
  haveI : FiniteDimensional ℂ V :=
    FiniteDimensional.of_injective ((extProj (Polynomial.X ^ q) q r).comp V.subtype) hV_inj
  let d := Module.finrank ℂ V
  let bV : Module.Basis (Fin d) ℂ V := Module.finBasis ℂ V
  -- Write `Ω = X^q - R` with `R.degree < q` and deform `Ω_t = X^q - t R` (`t = 0` is `X^q`, `t = 1` is `Ω`).
  let R : ℂ[X] := Polynomial.X ^ q - Ω
  have hR_deg : R.degree < (q : WithBot ℕ) := by
    by_cases hR0 : R = 0
    · rw [hR0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe q
    · have hle : R.natDegree ≤ q := by
        have h1 : R.degree ≤ max (Polynomial.X ^ q : ℂ[X]).degree Ω.degree := Polynomial.degree_sub_le _ _
        rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hΩm.ne_zero, hΩd, max_self,
          Polynomial.degree_eq_natDegree hR0] at h1
        exact WithBot.coe_le_coe.mp h1
      have hlt : R.natDegree < q := by
        refine lt_of_le_of_ne hle fun heq => ?_
        have hlc : R.coeff q = 0 := by
          simp only [R, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self]
          rw [← hΩd, hΩm.coeff_natDegree, sub_self]
        exact hR0 (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, heq, hlc]))
      rw [Polynomial.degree_eq_natDegree hR0]; exact WithBot.coe_lt_coe.mpr hlt
  let Ωt : ℂ → ℂ[X] := fun t => Polynomial.X ^ q - Polynomial.C t * R
  have hΩt_mon : ∀ t : ℂ, (Ωt t).Monic := fun t =>
    Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow q)
      (lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans (by simpa using add_le_add Polynomial.degree_C_le le_rfl))
        (by rw [Polynomial.degree_X_pow]; exact hR_deg))
  have hΩt_deg : ∀ t : ℂ, (Ωt t).natDegree = q := fun t => by
    have hdeg : (Ωt t).degree = (q : WithBot ℕ) := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow q
      · exact lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans (by simpa using add_le_add Polynomial.degree_C_le le_rfl))
          (by rw [Polynomial.degree_X_pow]; exact hR_deg)
    have hnat : ((Ωt t).natDegree : WithBot ℕ) = (q : WithBot ℕ) := by
      rw [← Polynomial.degree_eq_natDegree (hΩt_mon t).ne_zero, hdeg]
    exact WithBot.coe_eq_coe.mp hnat
  have hΩ0 : Ωt 0 = Polynomial.X ^ q := by simp [Ωt]
  have hΩ1 : Ωt 1 = Ω := by simp [Ωt, R]
  -- Every entry of `extProj (Ωt t) q k ω` is a univariate polynomial in `t`!
  have hproj_poly : ∀ (k : ℕ) (ω : ExtPoly k) (K : SubFin q k),
      ∃ P : ℂ[X], ∀ t : ℂ, extProj (Ωt t) q k ω K = P.eval t := by
    intro k ω K
    induction ω using Finsupp.induction_linear with
    | zero => exact ⟨0, fun t => by simp⟩
    | add x y hx hy =>
      obtain ⟨Px, hPx⟩ := hx; obtain ⟨Py, hPy⟩ := hy
      exact ⟨Px + Py, fun t => by simp [hPx t, hPy t]⟩
    | single S c =>
      have hent : ∀ i j : Fin k, ∃ Pij : ℂ[X], ∀ t : ℂ,
          ((Polynomial.X ^ (S.1.orderEmbOfFin S.2 j) : ℂ[X]) %ₘ Ωt t).coeff (K.1.orderEmbOfFin K.2 i).1 = Pij.eval t :=
        fun i j => modByMonic_linear_family_poly q R hR_deg (S.1.orderEmbOfFin S.2 j) (K.1.orderEmbOfFin K.2 i)
      choose Pij hPij using hent
      refine ⟨Polynomial.C c * (Matrix.of Pij).det, fun t => ?_⟩
      simp only [extProj, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
        Pi.smul_apply, smul_eq_mul, extProjBasis, Polynomial.eval_mul, Polynomial.eval_C]
      congr 1
      have hmap : (Matrix.of fun i j : Fin k =>
            ((Polynomial.X ^ (S.1.orderEmbOfFin S.2 j) : ℂ[X]) %ₘ Ωt t).coeff (K.1.orderEmbOfFin K.2 i).1) =
          (Polynomial.evalRingHom t).mapMatrix (Matrix.of Pij) := by
        ext i j; simp [RingHom.mapMatrix_apply, Matrix.map_apply, hPij i j t]
      rw [hmap, ← RingHom.map_det]
      rfl
  -- Step 1: Extract a `d × d` minor `Q(t)` of `[extProj (Ωt t) q r (bV j) K]` with `Q.eval 0 ≠ 0`!
  have hcol0_li : LinearIndependent ℂ (fun j : Fin d => extProj (Polynomial.X ^ q) q r (bV j).1) :=
    bV.linearIndependent.map' ((extProj (Polynomial.X ^ q) q r).comp V.subtype)
      (LinearMap.ker_eq_bot.mpr hV_inj)
  let P0 : Matrix (SubFin q r) (Fin d) ℂ := fun K j => extProj (Polynomial.X ^ q) q r (bV j).1 K
  have hP0_rk : P0.rank = d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker P0.mulVecLin
    have hker : LinearMap.ker P0.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro w hw
      have hlin : ∑ j : Fin d, w j • extProj (Polynomial.X ^ q) q r (bV j).1 = 0 := by
        ext K; simpa [P0, Matrix.mulVec, dotProduct, mul_comm] using congrFun hw K
      exact funext fun j => Fintype.linearIndependent_iff.mp hcol0_li w hlin j
    rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrn
    exact hrn
  obtain ⟨rowV, colV, hdet_sub⟩ := matrix_exists_nonzero_minor' P0 d hP0_rk
  have hdetP0 : (P0.submatrix rowV id).det ≠ 0 := by
    let eCol : Equiv.Perm (Fin d) := Equiv.ofBijective colV (Finite.injective_iff_bijective.mp colV.injective)
    have hsub_eq : P0.submatrix rowV colV = (P0.submatrix rowV id).submatrix id eCol := by
      ext i j; rfl
    rw [hsub_eq, Matrix.det_permute'] at hdet_sub
    intro h0; rw [h0, mul_zero] at hdet_sub; exact hdet_sub rfl
  choose Pmat hPmat using fun (i j : Fin d) => hproj_poly r (bV j).1 (rowV i)
  let Q : ℂ[X] := (Matrix.of Pmat).det
  have hQ0 : Q.eval 0 ≠ 0 := by
    have hev : Q.eval 0 = (P0.submatrix rowV id).det := by
      have h1 := RingHom.map_det (Polynomial.evalRingHom (0 : ℂ)) (Matrix.of Pmat)
      rw [show Q.eval 0 = (Polynomial.evalRingHom 0) (Matrix.of Pmat).det from rfl, h1]
      congr 1; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
        Matrix.submatrix_apply, id_eq, P0]
      rw [← hPmat i j 0, hΩ0]
    rw [hev]; exact hdetP0
  have hQ_ne : Q ≠ 0 := fun h0 => hQ0 (by rw [h0, Polynomial.eval_zero])
  -- Step 2: Every entry of the matrix of `TtildeMod (Ωt t) q r` is a polynomial `Tmat M K` in `t`!
  choose Tmat hTmat using fun (M : SubFin q (r + 1)) (K : SubFin q r) =>
    hproj_poly (r + 1) (Ttilde r (extLift q r (Pi.single K 1))) M
  have hTmat_eq : ∀ (t : ℂ) (M : SubFin q (r + 1)) (K : SubFin q r),
      TtildeMod (Ωt t) q r (Pi.single K 1) M = (Tmat M K).eval t := fun t M K => by
    simpa [TtildeMod] using hTmat M K t
  -- Step 3: Let `k_rk := Fintype.card (SubFin q r) - d`. Show every `(k_rk + 1) × (k_rk + 1)` minor of `Tmat` vanishes at `t = 1`!
  have hd_le : d ≤ Fintype.card (SubFin q r) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hV_inj
    simpa [d, Module.finrank_pi] using h1
  let k_rk := Fintype.card (SubFin q r) - d
  have hminors_zero : ∀ (rS : Fin (k_rk + 1) → SubFin q (r + 1)) (cS : Fin (k_rk + 1) → SubFin q r),
      ((Matrix.of fun M K => (Tmat M K).eval 1).submatrix rS cS).det = 0 := by
    intro rS cS
    let Mpoly : ℂ[X] := ((Matrix.of Tmat).submatrix rS cS).det
    have hM_ev : ∀ t : ℂ, Mpoly.eval t = ((Matrix.of fun M K => (Tmat M K).eval t).submatrix rS cS).det := fun t => by
      have h1 := RingHom.map_det (Polynomial.evalRingHom t) ((Matrix.of Tmat).submatrix rS cS)
      rw [show Mpoly.eval t = (Polynomial.evalRingHom t) _ from rfl, h1]
      congr 1
    -- For every `t` with `Q.eval t ≠ 0`, `ker (TtildeMod (Ωt t) q r)` has dimension `≥ d`, so `rank ≤ k_rk`, so `Mpoly.eval t = 0`!
    have hQM_zero : ∀ t : ℂ, (Q * Mpoly).eval t = 0 := fun t => by
      rw [Polynomial.eval_mul]
      by_cases hQt : Q.eval t = 0
      · rw [hQt, zero_mul]
      · suffices hMt : Mpoly.eval t = 0 by rw [hMt, mul_zero]
        -- Build `d` linearly independent vectors in `ker (TtildeMod (Ωt t) q r)`!
        have hker_t : ∀ j : Fin d, extProj (Ωt t) q r (bV j).1 ∈ LinearMap.ker (TtildeMod (Ωt t) q r) := fun j => by
          rw [LinearMap.mem_ker]
          have hint := congrFun (congrArg DFunLike.coe (theorem_3_12_intertwining (hΩt_mon t) (hΩt_deg t) hr)) (bV j).1
          simp only [LinearMap.comp_apply] at hint
          rw [← hint]
          have h0 : Ttilde r (bV j).1 = 0 := hV_ker (bV j).2
          rw [h0, map_zero]
        have hli_t : LinearIndependent ℂ (fun j : Fin d =>
            (⟨extProj (Ωt t) q r (bV j).1, hker_t j⟩ : LinearMap.ker (TtildeMod (Ωt t) q r))) := by
          rw [Fintype.linearIndependent_iff]; intro v hv
          let A : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => (Pmat i j).eval t
          have hAv : A.mulVec v = 0 := by
            ext i
            have hi := congrFun (congrArg Subtype.val hv) (rowV i)
            simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Submodule.coe_zero, Pi.zero_apply] at hi
            simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
            simpa [hPmat i _ t, mul_comm] using hi
          have hAdet : A.det ≠ 0 := by
            have h1 := RingHom.map_det (Polynomial.evalRingHom t) (Matrix.of Pmat)
            have : A.det = Q.eval t := by
              rw [show Q.eval t = (Polynomial.evalRingHom t) (Matrix.of Pmat).det from rfl, h1]
              rfl
            rw [this]; exact hQt
          exact fun j => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hAdet hAv) j
        have hker_ge : d ≤ Module.finrank ℂ (LinearMap.ker (TtildeMod (Ωt t) q r)) := by
          simpa using hli_t.fintype_card_le_finrank
        have hrn := LinearMap.finrank_range_add_finrank_ker (TtildeMod (Ωt t) q r)
        rw [Module.finrank_pi] at hrn
        have hrk_le : Module.finrank ℂ (LinearMap.range (TtildeMod (Ωt t) q r)) ≤ k_rk := by omega
        -- Relate `Matrix.of (fun M K => (Tmat M K).eval t)` to `TtildeMod (Ωt t) q r`:
        let T_t : Matrix (SubFin q (r + 1)) (SubFin q r) ℂ := Matrix.of fun M K => (Tmat M K).eval t
        have hT_eq : T_t.mulVecLin = TtildeMod (Ωt t) q r := by
          ext K M
          simp only [LinearMap.comp_apply, LinearMap.single_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, T_t, Matrix.of_apply]
          rw [Finset.sum_eq_single K]
          · simp [hTmat_eq t M K]
          · intro L _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ K) h
        -- If `(T_t.submatrix rS cS).det ≠ 0`, its `k_rk + 1` columns are linearly independent in `range T_t.mulVecLin`, contradiction!
        rw [hM_ev t]
        by_contra hdet_ne
        let f_col : (Fin (k_rk + 1) → ℂ) →ₗ[ℂ] (SubFin q r → ℂ) :=
          { toFun := fun v K => ∑ j : Fin (k_rk + 1), if cS j = K then v j else 0
            map_add' := fun u v => by
              ext K; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
            map_smul' := fun c u => by
              ext K; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp }
        let f_row : (SubFin q (r + 1) → ℂ) →ₗ[ℂ] (Fin (k_rk + 1) → ℂ) :=
          { toFun := fun w i => w (rS i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        have hcomp : (T_t.submatrix rS cS).mulVecLin = f_row.comp (T_t.mulVecLin.comp f_col) := by
          apply LinearMap.ext; intro v; ext i
          simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
            Matrix.submatrix_apply, f_row, f_col, LinearMap.coe_mk, AddHom.coe_mk]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single (cS j)]
          · rw [if_pos rfl]
          · intro K _ hne; rw [if_neg hne.symm, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsub_rk : Module.finrank ℂ (LinearMap.range (T_t.submatrix rS cS).mulVecLin) = k_rk + 1 := by
          have hrn' := LinearMap.finrank_range_add_finrank_ker (T_t.submatrix rS cS).mulVecLin
          have hker' : LinearMap.ker (T_t.submatrix rS cS).mulVecLin = ⊥ := by
            rw [Submodule.eq_bot_iff]; intro w hw; exact Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hw
          rw [hker', finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrn'
          exact hrn'
        have hle_rk : k_rk + 1 ≤ Module.finrank ℂ (LinearMap.range (TtildeMod (Ωt t) q r)) := by
          rw [← hsub_rk, hcomp, LinearMap.range_comp, ← hT_eq]
          exact (Submodule.finrank_map_le _ _).trans
            (Submodule.finrank_mono (LinearMap.range_comp_le_range f_col T_t.mulVecLin))
        omega
    have hQM_poly0 : Q * Mpoly = 0 := by
      by_contra hne
      have hsub : Set.univ ⊆ ((Q * Mpoly).roots.toFinset : Set ℂ) := fun t _ => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
        exact hQM_zero t
      exact Set.infinite_univ (Set.Finite.subset (Finset.finite_toSet _) hsub)
    have hMpoly0 : Mpoly = 0 := (mul_eq_zero.mp hQM_poly0).resolve_left hQ_ne
    rw [← hM_ev 1, hMpoly0, Polynomial.eval_zero]
  -- Step 4: Vanishing of all `(k_rk + 1) × (k_rk + 1)` minors of `T_1` forces `rank T_1 ≤ k_rk`, hence `d ≤ finrank ker`!
  let T1 : Matrix (SubFin q (r + 1)) (SubFin q r) ℂ := Matrix.of fun M K => (Tmat M K).eval 1
  have hT1_eq : T1.mulVecLin = TtildeMod Ω q r := by
    ext K M
    simp only [LinearMap.comp_apply, LinearMap.single_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, T1, Matrix.of_apply]
    rw [Finset.sum_eq_single K]
    · simp only [Pi.single_eq_same, mul_one]
      rw [← hΩ1, hTmat_eq 1 M K]
    · intro L _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ K) h
  have hrk_le : T1.rank ≤ k_rk :=
    Nat.lt_succ_iff.mp (rank_lt_of_all_minors_zero T1 (k_rk + 1) hminors_zero)
  have hrn := LinearMap.finrank_range_add_finrank_ker (TtildeMod Ω q r)
  rw [← hT1_eq] at hrn
  rw [Module.finrank_pi] at hrn
  change T1.rank + Module.finrank ℂ (LinearMap.ker T1.mulVecLin) = _ at hrn
  rw [hT1_eq] at hrn
  omega

/-- Box coefficients `b_d = [q^d] [2p+1 choose p]_q`, degree-`d` slack, and total box lower bound `S(p)`. -/
def boxCoeff (p d : ℕ) : ℕ :=
  ((Finset.univ : Finset (SubFin (2 * p + 1) p)).filter fun K => degSubFin K = d).card

def boxSlack (p d : ℕ) : ℤ :=
  (boxCoeff p d : ℤ) - (if 1 ≤ d then (boxCoeff p (d - 1) : ℤ) else 0) -
    (if p + 2 ≤ d then (boxCoeff p (d - p - 2) : ℤ) else 0)

def boxLowerBound (p : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (p * (p + 1) + 1), (boxSlack p d).toNat

/-- **Theorem 3.12(3b) (Unconditional all-`p` lower bound `dim ker L^{signless}(2p + 1, p)(α) ≥ S(p)`).** -/
theorem theorem_3_12_Sp_lower_bound {p : ℕ} (hp : 1 ≤ p) {α : Fin (2 * p + 1) → ℂ}
    (hα : Function.Injective α) :
    boxLowerBound p ≤ Module.finrank ℂ (LinearMap.ker (logDerivMat false (2 * p + 1) p α).mulVecLin) := by
  classical
  -- Define the graded box submodules `B_d ≤ extDegSubmodule p d` (all elements `< 2p + 1`) and target `C_d` (`< 2p + 2`).
  let B (d : ℕ) : Submodule ℂ (ExtPoly p) :=
    { carrier := {ω | ∀ S ∈ ω.support, degSubNat S = d ∧ ∀ x ∈ S.1, x < 2 * p + 1}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy S hS =>
        (Finset.mem_union.mp (Finsupp.support_add hS)).elim (hx S) (hy S)
      smul_mem' := fun _ {x} hx S hS => hx S (Finsupp.support_smul hS) }
  let C (d : ℕ) : Submodule ℂ (ExtPoly (p + 1)) :=
    { carrier := {ω | ∀ T ∈ ω.support, degSubNat T + 1 = d ∧ ∀ x ∈ T.1, x < 2 * p + 2}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy T hT =>
        (Finset.mem_union.mp (Finsupp.support_add hT)).elim (hx T) (hy T)
      smul_mem' := fun _ {x} hx T hT => hx T (Finsupp.support_smul hT) }
  -- `Ttilde p` maps `B d` into `C d`!
  let Tbox (d : ℕ) : B d →ₗ[ℂ] C d :=
    { toFun := fun ω => ⟨Ttilde p ω.1, fun T hT => by
        have hsum : Ttilde p ω.1 = ∑ S ∈ ω.1.support, ω.1 S • TtildeBasis p S := by
          conv_lhs => rw [← Finsupp.sum_single ω.1, Finsupp.sum, map_sum]
          exact Finset.sum_congr rfl fun S _ => by rw [TtildeR_single]
        rw [hsum] at hT
        obtain ⟨S, hS, hTS⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hT)
        have hTB := Finsupp.support_smul hTS
        refine ⟨by rw [TtildeBasis_deg hp S hTB, (ω.2 S hS).1], ?_⟩
        -- Every element of `T ∈ (TtildeBasis p S).support` is either `p - 1 - |A| < 2p + 2` or `s` or `s + 1` (`s ∈ S`), hence `< 2p + 2`!
        unfold TtildeBasis at hTB
        rw [if_neg (by omega)] at hTB
        obtain ⟨A, hA, hTA⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hTB)
        have hTA' := Finsupp.support_smul hTA
        cases hsh : shiftSubset S A with
        | none => rw [hsh] at hTA'; simp at hTA'
        | some S' =>
          rw [hsh] at hTA'
          dsimp only at hTA'
          unfold wedgeMonoBasis at hTA'
          by_cases hnot : p - 1 - A.card ∉ S'.1
          · rw [dif_pos hnot] at hTA'
            have hTeq : T = ⟨insert (p - 1 - A.card) S'.1, by rw [Finset.card_insert_of_notMem hnot, S'.2]⟩ :=
              Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hTA'))
            have hS'_def : S'.1 = S.1.image (fun x => if x ∈ A then x + 1 else x) := by
              unfold shiftSubset at hsh; dsimp only at hsh; split_ifs at hsh with hc
              exact congrArg Subtype.val (Option.some.inj hsh).symm
            intro x hx
            rw [hTeq] at hx
            rcases Finset.mem_insert.mp hx with rfl | hxS'
            · omega
            · rw [hS'_def] at hxS'
              obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hxS'
              have hylt := (ω.2 S hS).2 y hyS
              split_ifs <;> omega
          · rw [dif_neg hnot] at hTA'; simp at hTA'⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  -- Construct coordinate equivalences `eB d` and `eC d` first so `FiniteDimensional` instances are available everywhere!
  let eB (d : ℕ) : B d ≃ₗ[ℂ] extModDegSubmodule (2 * p + 1) p d :=
    { toFun := fun ω => ⟨extProj (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p ω.1, fun K hne => by
        have hsum : ω.1 = ∑ S ∈ ω.1.support, ω.1 S • Finsupp.single S 1 := by
          conv_lhs => rw [← Finsupp.sum_single ω.1, Finsupp.sum]
          exact Finset.sum_congr rfl fun S _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsum, map_sum, Finset.sum_apply] at hne
        obtain ⟨S, hS, hSne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [map_smul, Pi.smul_apply, smul_eq_mul, extProj_X_pow_single] at hSne
        have hKS : K.1.map Fin.valEmbedding = S.1 := by by_contra h; simp [h] at hSne
        rw [← degSubNat_map_val K]; simp only [degSubNat, hKS]; exact (ω.2 S hS).1⟩
      invFun := fun v => ⟨extLift (2 * p + 1) p v.1, fun S hS => by
        simp only [extLift, subFinToSubNat, LinearMap.coe_mk, AddHom.coe_mk] at hS
        obtain ⟨K, _, hKS⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hS)
        have hKne : v.1 K ≠ 0 := by intro h0; rw [h0, zero_smul] at hKS; simp at hKS
        have hSeq : S = ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩ :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hKS))
        rw [hSeq]; refine ⟨by rw [degSubNat_map_val K]; exact v.2 K hKne, fun x hx => ?_⟩
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      left_inv := fun ω => Subtype.ext (by
        have hS_fix : ∀ S : SubNat p, (∀ x ∈ S.1, x < 2 * p + 1) →
            extLift (2 * p + 1) p (extProj (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p (Finsupp.single S 1)) =
            Finsupp.single S 1 := fun S hlt => by
          let K0 : SubFin (2 * p + 1) p :=
            ⟨S.1.attach.image fun x => ⟨x.1, hlt x.1 x.2⟩, by
              rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
                Finset.card_attach, S.2]⟩
          have hK0 : K0.1.map Fin.valEmbedding = S.1 := by
            ext u; simp only [K0, Finset.mem_map, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Fin.valEmbedding_apply]
            constructor
            · rintro ⟨v, ⟨z, hz, hv⟩, h⟩; have hzu : z = u := (by rw [← h, ← hv]); exact hzu ▸ hz
            · intro hu; exact ⟨⟨u, hlt u hu⟩, ⟨u, hu, rfl⟩, rfl⟩
          simp only [extLift, subFinToSubNat, LinearMap.coe_mk, AddHom.coe_mk, extProj_X_pow_single]
          rw [Finset.sum_eq_single K0]
          · simp [hK0]
          · intro K _ hne
            have hne' : K.1.map Fin.valEmbedding ≠ S.1 := fun h => hne (Subtype.ext (by
              ext u; have := Finset.ext_iff.mp (h.trans hK0.symm) u.1
              simpa [Finset.mem_map, Fin.valEmbedding_apply, Fin.val_inj] using this))
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ K0) h
        dsimp only
        conv_lhs => rw [← Finsupp.sum_single ω.1, Finsupp.sum]
        conv_rhs => rw [← Finsupp.sum_single ω.1, Finsupp.sum]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [show Finsupp.single S (ω.1 S) = ω.1 S • Finsupp.single S 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
          map_smul, map_smul, hS_fix S (ω.2 S hS).2])
      right_inv := fun v => Subtype.ext (extProj_comp_extLift (Polynomial.monic_X_pow (2 * p + 1)) (Polynomial.natDegree_X_pow (2 * p + 1)) p v.1) }
  let eC (d : ℕ) : C d ≃ₗ[ℂ] extModShiftSubmodule (2 * p + 2) (p + 1) d :=
    { toFun := fun ω => ⟨extProj (Polynomial.X ^ (2 * p + 2)) (2 * p + 2) (p + 1) ω.1, fun K hne => by
        have hsum : ω.1 = ∑ S ∈ ω.1.support, ω.1 S • Finsupp.single S 1 := by
          conv_lhs => rw [← Finsupp.sum_single ω.1, Finsupp.sum]
          exact Finset.sum_congr rfl fun S _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsum, map_sum, Finset.sum_apply] at hne
        obtain ⟨S, hS, hSne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [map_smul, Pi.smul_apply, smul_eq_mul, extProj_X_pow_single] at hSne
        have hKS : K.1.map Fin.valEmbedding = S.1 := by by_contra h; simp [h] at hSne
        rw [← degSubNat_map_val K]; simp only [degSubNat, hKS]; exact (ω.2 S hS).1⟩
      invFun := fun v => ⟨extLift (2 * p + 2) (p + 1) v.1, fun S hS => by
        simp only [extLift, subFinToSubNat, LinearMap.coe_mk, AddHom.coe_mk] at hS
        obtain ⟨K, _, hKS⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hS)
        have hKne : v.1 K ≠ 0 := by intro h0; rw [h0, zero_smul] at hKS; simp at hKS
        have hSeq : S = ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩ :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hKS))
        rw [hSeq]; refine ⟨by rw [degSubNat_map_val K]; exact v.2 K hKne, fun x hx => ?_⟩
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      left_inv := fun ω => Subtype.ext (by
        have hS_fix : ∀ S : SubNat (p + 1), (∀ x ∈ S.1, x < 2 * p + 2) →
            extLift (2 * p + 2) (p + 1) (extProj (Polynomial.X ^ (2 * p + 2)) (2 * p + 2) (p + 1) (Finsupp.single S 1)) =
            Finsupp.single S 1 := fun S hlt => by
          let K0 : SubFin (2 * p + 2) (p + 1) :=
            ⟨S.1.attach.image fun x => ⟨x.1, hlt x.1 x.2⟩, by
              rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
                Finset.card_attach, S.2]⟩
          have hK0 : K0.1.map Fin.valEmbedding = S.1 := by
            ext u; simp only [K0, Finset.mem_map, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Fin.valEmbedding_apply]
            constructor
            · rintro ⟨v, ⟨z, hz, hv⟩, h⟩; have hzu : z = u := (by rw [← h, ← hv]); exact hzu ▸ hz
            · intro hu; exact ⟨⟨u, hlt u hu⟩, ⟨u, hu, rfl⟩, rfl⟩
          simp only [extLift, subFinToSubNat, LinearMap.coe_mk, AddHom.coe_mk, extProj_X_pow_single]
          rw [Finset.sum_eq_single K0]
          · simp [hK0]
          · intro K _ hne
            have hne' : K.1.map Fin.valEmbedding ≠ S.1 := fun h => hne (Subtype.ext (by
              ext u; have := Finset.ext_iff.mp (h.trans hK0.symm) u.1
              simpa [Finset.mem_map, Fin.valEmbedding_apply, Fin.val_inj] using this))
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ K0) h
        dsimp only
        conv_lhs => rw [← Finsupp.sum_single ω.1, Finsupp.sum]
        conv_rhs => rw [← Finsupp.sum_single ω.1, Finsupp.sum]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [show Finsupp.single S (ω.1 S) = ω.1 S • Finsupp.single S 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
          map_smul, map_smul, hS_fix S (ω.2 S hS).2])
      right_inv := fun v => Subtype.ext (extProj_comp_extLift (Polynomial.monic_X_pow (2 * p + 2)) (Polynomial.natDegree_X_pow (2 * p + 2)) (p + 1) v.1) }
  haveI hfdB : ∀ d, FiniteDimensional ℂ (B d) := fun d => (eB d).symm.finiteDimensional
  haveI hfdC : ∀ d, FiniteDimensional ℂ (C d) := fun d => (eC d).symm.finiteDimensional
  have hdimB : ∀ d, Module.finrank ℂ (B d) = boxCoeff p d := fun d => by
    rw [LinearEquiv.finrank_eq (eB d), finrank_extModDegSubmodule]; rfl
  have hdimC : ∀ d, (Module.finrank ℂ (C d) : ℤ) =
      (if 1 ≤ d then (boxCoeff p (d - 1) : ℤ) else 0) + (if p + 2 ≤ d then (boxCoeff p (d - p - 2) : ℤ) else 0) := fun d => by
    rw [LinearEquiv.finrank_eq (eC d), finrank_extModShiftSubmodule]
    cases d with
    | zero =>
      have hemp : (Finset.univ : Finset (SubFin (2 * p + 2) (p + 1))).filter (fun K => degSubFin K + 1 = 0) = ∅ := by
        ext K; simp
      rw [hemp, Finset.card_empty]; simp
    | succ d' =>
      have hsym : qBinom (2 * p + 1) (p + 1) = qBinom (2 * p + 1) p := by
        have := qBinom_symm (n := 2 * p + 1) (k := p + 1) (by omega)
        simpa [show 2 * p + 1 - (p + 1) = p by omega] using this.symm
      have htop := qBinom_pascal_top (n := 2 * p + 1) (k := p) (by omega)
      rw [show 2 * p + 1 - p = p + 1 by omega, hsym] at htop
      have hc := congrArg (fun P : ℤ[X] => P.coeff d') htop
      dsimp only at hc
      rw [qBinom_coeff, Polynomial.coeff_add, qBinom_coeff, Polynomial.coeff_X_pow_mul'] at hc
      have hfilt : ((Finset.univ : Finset (SubFin (2 * p + 2) (p + 1))).filter fun K => degSubFin K + 1 = d' + 1).card =
          ((Finset.univ : Finset (SubFin (2 * p + 2) (p + 1))).filter fun K => degSubFin K = d').card := by
        congr 1; ext K; simp
      rw [hfilt]
      change (((Finset.univ : Finset (SubFin (2 * p + 1 + 1) (p + 1))).filter fun K => degSubFin K = d').card : ℤ) = _
      rw [hc]
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs with h1
      · rw [qBinom_coeff, show d' - (p + 1) = d' + 1 - p - 2 by omega]; rfl
      · rfl
  -- In every degree `d`, `finrank ker (Tbox d) ≥ (boxSlack p d).toNat`!
  have hker_deg : ∀ d, (boxSlack p d).toNat ≤ Module.finrank ℂ (LinearMap.ker (Tbox d)) := fun d => by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Tbox d)
    have hle := Submodule.finrank_le (LinearMap.range (Tbox d))
    have hB := hdimB d
    have hC := hdimC d
    simp only [boxSlack]
    omega
  -- Sum the kernels `K_d := (ker (Tbox d)).map (B d).subtype` across `d ∈ range (p * (p + 1) + 1)`:
  -- they are independent (distinct homogeneous degrees!), lie in `ker (Ttilde p)`, and project injectively mod `t^{2p+1}`!
  let Ksub (d : ℕ) : Submodule ℂ (ExtPoly p) := (LinearMap.ker (Tbox d)).map (B d).subtype
  let V : Submodule ℂ (ExtPoly p) := ⨆ d ∈ Finset.range (p * (p + 1) + 1), Ksub d
  have hV_ker : V ≤ LinearMap.ker (Ttilde p) := by
    rw [iSup₂_le_iff]; intro d _ ω hω
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hω
    exact congrArg Subtype.val hu
  have hV_box : ∀ ω ∈ V, ∀ S ∈ ω.support, ∀ x ∈ S.1, x < 2 * p + 1 := by
    intro ω hω
    have hle : V ≤ { carrier := {ω | ∀ S ∈ ω.support, ∀ x ∈ S.1, x < 2 * p + 1}
                     zero_mem' := by simp
                     add_mem' := fun {x y} hx hy S hS =>
                       (Finset.mem_union.mp (Finsupp.support_add hS)).elim (hx S) (hy S)
                     smul_mem' := fun _ {x} hx S hS => hx S (Finsupp.support_smul hS) : Submodule ℂ (ExtPoly p) } := by
      rw [iSup₂_le_iff]; intro d _ u hu
      obtain ⟨v, _, rfl⟩ := Submodule.mem_map.mp hu
      exact fun S hS => (v.2 S hS).2
    exact hle hω
  have hV_inj : Function.Injective ((extProj (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p).comp V.subtype) := by
    rw [injective_iff_map_eq_zero]; intro ⟨ω, hω⟩ h0
    apply Subtype.ext; dsimp only at h0 ⊢
    ext S
    by_cases hlt : ∀ x ∈ S.1, x < 2 * p + 1
    · let K0 : SubFin (2 * p + 1) p :=
        ⟨S.1.attach.image fun x => ⟨x.1, hlt x.1 x.2⟩, by
          rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, S.2]⟩
      have hK0 : K0.1.map Fin.valEmbedding = S.1 := by
        ext u; simp only [K0, Finset.mem_map, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Fin.valEmbedding_apply]
        constructor
        · rintro ⟨v, ⟨z, hz, hv⟩, h⟩; have hzu : z = u := (by rw [← h, ← hv]); exact hzu ▸ hz
        · intro hu; exact ⟨⟨u, hlt u hu⟩, ⟨u, hu, rfl⟩, rfl⟩
      have hprojK : extProj (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p ω K0 = ω S := by
        conv_lhs => rw [← Finsupp.sum_single ω, Finsupp.sum]
        rw [map_sum, Finset.sum_apply]
        by_cases hS : S ∈ ω.support
        · rw [Finset.sum_eq_single S]
          · rw [show Finsupp.single S (ω S) = ω S • Finsupp.single S 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
              map_smul, Pi.smul_apply, smul_eq_mul, extProj_X_pow_single, if_pos hK0, mul_one]
          · intro T _ hne
            rw [show Finsupp.single T (ω T) = ω T • Finsupp.single T 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
              map_smul, Pi.smul_apply, smul_eq_mul, extProj_X_pow_single,
              if_neg (fun h => hne (Subtype.ext (h.symm.trans hK0))), mul_zero]
          · intro h; exact absurd hS h
        · rw [Finsupp.notMem_support_iff.mp hS]
          refine Finset.sum_eq_zero fun T hT => ?_
          have hne : T ≠ S := fun h => hS (h ▸ hT)
          rw [show Finsupp.single T (ω T) = ω T • Finsupp.single T 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
            map_smul, Pi.smul_apply, smul_eq_mul, extProj_X_pow_single,
            if_neg (fun h => hne (Subtype.ext (h.symm.trans hK0))), mul_zero]
      rw [← hprojK]; exact congrFun h0 K0
    · by_contra hne
      exact hlt (hV_box ω hω S (Finsupp.mem_support_iff.mpr hne))
  -- Compute `finrank V ≥ boxLowerBound p` using independence of distinct homogeneous degrees!
  have hind : iSupIndep (fun d : Fin (p * (p + 1) + 1) => Ksub d.1) := by
    rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro ω hω1 hω2
    have hdeg1 : ∀ S ∈ ω.support, degSubNat S = i.1 := by
      obtain ⟨v, _, rfl⟩ := Submodule.mem_map.mp hω1
      exact fun S hS => (v.2 S hS).1
    have hdeg2 : ∀ S ∈ ω.support, degSubNat S ≠ i.1 := by
      have hle : (⨆ (j : Fin (p * (p + 1) + 1)) (_ : j ≠ i), Ksub j.1) ≤
          { carrier := {u | ∀ S ∈ u.support, degSubNat S ≠ i.1}
            zero_mem' := by simp
            add_mem' := fun {x y} hx hy S hS =>
              (Finset.mem_union.mp (Finsupp.support_add hS)).elim (hx S) (hy S)
            smul_mem' := fun _ {x} hx S hS => hx S (Finsupp.support_smul hS) : Submodule ℂ (ExtPoly p) } := by
        rw [iSup₂_le_iff]; intro j hji u hu
        obtain ⟨v, _, rfl⟩ := Submodule.mem_map.mp hu
        exact fun S hS => by rw [(v.2 S hS).1]; exact fun h => hji (Fin.ext h)
      exact hle hω2
    ext S; by_contra hne
    have hS : S ∈ ω.support := Finsupp.mem_support_iff.mpr hne
    exact hdeg2 S hS (hdeg1 S hS)
  have hV_eq : V = ⨆ d : Fin (p * (p + 1) + 1), Ksub d.1 := by
    apply le_antisymm
    · rw [iSup₂_le_iff]; intro d hd
      exact le_iSup (fun i : Fin (p * (p + 1) + 1) => Ksub i.1) ⟨d, Finset.mem_range.mp hd⟩
    · rw [iSup_le_iff]; intro i
      exact le_iSup₂ (f := fun d _ => Ksub d) i.1 (Finset.mem_range.mpr i.2)
  haveI : ∀ d : ℕ, FiniteDimensional ℂ (Ksub d) := fun d => Module.Finite.map (LinearMap.ker (Tbox d)) (B d).subtype
  have hfinrank_sup_range : ∀ m : ℕ, m ≤ p * (p + 1) + 1 →
      Module.finrank ℂ (⨆ d ∈ Finset.range m, Ksub d : Submodule ℂ (ExtPoly p)) =
        ∑ d ∈ Finset.range m, Module.finrank ℂ (Ksub d) := by
    intro m
    induction m with
    | zero => intro _; rw [show (⨆ d ∈ Finset.range 0, Ksub d : Submodule ℂ (ExtPoly p)) = ⊥ by simp, finrank_bot, Finset.range_zero, Finset.sum_empty]
    | succ k ih =>
      intro hk
      have hsplit : (⨆ d ∈ Finset.range (k + 1), Ksub d : Submodule ℂ (ExtPoly p)) =
          (⨆ d ∈ Finset.range k, Ksub d) ⊔ Ksub k := by
        rw [Finset.range_add_one, Finset.iSup_insert, sup_comm]
      have hdisj : Disjoint (⨆ d ∈ Finset.range k, Ksub d : Submodule ℂ (ExtPoly p)) (Ksub k) := by
        have hle_other : (⨆ d ∈ Finset.range k, Ksub d : Submodule ℂ (ExtPoly p)) ≤
            ⨆ (j : Fin (p * (p + 1) + 1)) (_ : j ≠ ⟨k, hk⟩), Ksub j.1 := by
          rw [iSup₂_le_iff]; intro d hd
          have hdk : d < k := Finset.mem_range.mp hd
          exact le_iSup₂ (f := fun (j : Fin (p * (p + 1) + 1)) (_ : j ≠ ⟨k, hk⟩) => Ksub j.1)
            ⟨d, lt_trans hdk hk⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        exact (iSupIndep_def.mp hind ⟨k, hk⟩).symm.mono_left hle_other
      haveI hfd_prev : FiniteDimensional ℂ (⨆ d ∈ Finset.range k, Ksub d : Submodule ℂ (ExtPoly p)) := by
        clear ih hsplit hdisj
        induction k with
        | zero =>
          rw [show (⨆ d ∈ Finset.range 0, Ksub d : Submodule ℂ (ExtPoly p)) = ⊥ by simp]
          infer_instance
        | succ m ihm =>
          rw [Finset.range_add_one, Finset.iSup_insert]
          haveI := ihm (by omega)
          infer_instance
      rw [hsplit]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (⨆ d ∈ Finset.range k, Ksub d : Submodule ℂ (ExtPoly p)) (Ksub k)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
      rw [hadd, ih (by omega), Finset.sum_range_succ]
  have hdimV : boxLowerBound p ≤ Module.finrank ℂ V := by
    rw [show Module.finrank ℂ V = ∑ d ∈ Finset.range (p * (p + 1) + 1), Module.finrank ℂ (Ksub d) from
      hfinrank_sup_range (p * (p + 1) + 1) le_rfl, boxLowerBound]
    refine Finset.sum_le_sum fun d _ => ?_
    have hmap : Module.finrank ℂ (Ksub d) = Module.finrank ℂ (LinearMap.ker (Tbox d)) :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (B d).subtype Subtype.val_injective (LinearMap.ker (Tbox d)))).symm
    rw [hmap]; exact hker_deg d
  -- Apply `theorem_3_12_zariski_specialization` to `Ω = omegaPoly α univ`, then `theorem_3_12_similarity` and `complementOp_eq_transpose_logDeriv`!
  let Ω := omegaPoly α Finset.univ
  have hΩm : Ω.Monic := omegaPoly_monic α Finset.univ
  have hΩd : Ω.natDegree = 2 * p + 1 := by rw [omegaPoly_natDegree, Finset.card_univ, Fintype.card_fin]
  have hspec := theorem_3_12_zariski_specialization (q := 2 * p + 1) (r := p) hp V hV_ker hV_inj hΩm hΩd
  obtain ⟨E_r, E_rp1, hsim⟩ := theorem_3_12_similarity (q := 2 * p + 1) (r := p) hp hα
  have hker_sim : Module.finrank ℂ (LinearMap.ker (TtildeMod Ω (2 * p + 1) p)) =
      Module.finrank ℂ (LinearMap.ker (complementOp (2 * p + 1) p α).mulVecLin) := by
    let eK : LinearMap.ker (TtildeMod Ω (2 * p + 1) p) ≃ₗ[ℂ]
        LinearMap.ker (complementOp (2 * p + 1) p α).mulVecLin :=
      { toFun := fun ⟨v, hv⟩ => ⟨E_r v, by
          rw [LinearMap.mem_ker]
          have h := congrFun (congrArg DFunLike.coe hsim) v
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
          rw [← h, hv, map_zero]⟩
        invFun := fun ⟨w, hw⟩ => ⟨E_r.symm w, by
          rw [LinearMap.mem_ker]; apply E_rp1.injective
          have h := congrFun (congrArg DFunLike.coe hsim) (E_r.symm w)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
          rw [h, hw, map_zero]⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
        left_inv := fun ⟨v, _⟩ => Subtype.ext (E_r.symm_apply_apply v)
        right_inv := fun ⟨w, _⟩ => Subtype.ext (E_r.apply_symm_apply w) }
    exact LinearEquiv.finrank_eq eK
  -- On `q = 2p + 1`, `complementOp (2p + 1) p α` is conjugate to `(logDerivMat false (2p + 1) p α)ᵀ`,
  -- whose kernel dimension equals `dim ker (logDerivMat false (2p + 1) p α)` (square matrix)!
  have hker_sq : Module.finrank ℂ (LinearMap.ker (complementOp (2 * p + 1) p α).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (logDerivMat false (2 * p + 1) p α).mulVecLin) := by
    let eR : SubFin (2 * p + 1) (p + 1) ≃ SubFin (2 * p + 1) p :=
      { toFun := fun M => ⟨M.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, M.2]; omega⟩
        invFun := fun I => ⟨I.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega⟩
        left_inv := fun M => Subtype.ext (compl_compl M.1)
        right_inv := fun I => Subtype.ext (compl_compl I.1) }
    let eC : SubFin (2 * p + 1) p ≃ SubFin (2 * p + 1) (p + 1) :=
      { toFun := fun K => ⟨K.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, K.2]; omega⟩
        invFun := fun J => ⟨J.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, J.2]; omega⟩
        left_inv := fun K => Subtype.ext (compl_compl K.1)
        right_inv := fun J => Subtype.ext (compl_compl J.1) }
    have hmat : ∀ M K, complementOp (2 * p + 1) p α M K = (logDerivMat false (2 * p + 1) p α)ᵀ (eR M) (eC K) :=
      complementOp_eq_transpose_logDeriv (q := 2 * p + 1) (p := p) (r := p) (by omega) α
    have hco : Module.finrank ℂ (LinearMap.ker (complementOp (2 * p + 1) p α).mulVecLin) =
        Module.finrank ℂ (LinearMap.ker (logDerivMat false (2 * p + 1) p α)ᵀ.mulVecLin) := by
      let eKer : LinearMap.ker (complementOp (2 * p + 1) p α).mulVecLin ≃ₗ[ℂ]
          LinearMap.ker (logDerivMat false (2 * p + 1) p α)ᵀ.mulVecLin :=
        { toFun := fun ⟨v, hv⟩ => ⟨v ∘ eC.symm, by
            rw [LinearMap.mem_ker]; ext I
            have h0 := congrFun hv (eR.symm I)
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, Function.comp_apply] at h0 ⊢
            rw [← h0, ← Equiv.sum_comp eC]
            exact Finset.sum_congr rfl fun K _ => by rw [hmat, eR.apply_symm_apply, eC.symm_apply_apply]⟩
          invFun := fun ⟨w, hw⟩ => ⟨w ∘ eC, by
            rw [LinearMap.mem_ker]; ext M
            have h0 := congrFun hw (eR M)
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, Function.comp_apply] at h0 ⊢
            rw [← h0, ← Equiv.sum_comp eC]
            exact Finset.sum_congr rfl fun K _ => by rw [hmat]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun K => by simp)
          right_inv := fun ⟨w, _⟩ => Subtype.ext (funext fun J => by simp) }
      exact LinearEquiv.finrank_eq eKer
    have hrn1 := LinearMap.finrank_range_add_finrank_ker (logDerivMat false (2 * p + 1) p α).mulVecLin
    have hrn2 := LinearMap.finrank_range_add_finrank_ker (logDerivMat false (2 * p + 1) p α)ᵀ.mulVecLin
    change (logDerivMat false (2 * p + 1) p α).rank + _ = _ at hrn1
    change (logDerivMat false (2 * p + 1) p α)ᵀ.rank + _ = _ at hrn2
    rw [Matrix.rank_transpose] at hrn2
    rw [Module.finrank_pi, Fintype.card_congr eR] at hrn2
    rw [Module.finrank_pi] at hrn1
    omega
  omega

/-- Bijection between `SubFin (2 * p + 1) p` of degree `D` and partitions of `D` fitting in the `p × (p + 1)` box. -/
lemma boxCoeff_eq_card_boxPartitions (p D : ℕ) :
    boxCoeff p D =
      ((Finset.univ : Finset (Nat.Partition D)).filter fun lam =>
        lam.parts.card ≤ p ∧ ∀ x ∈ lam.parts, x ≤ p + 1).card := by
  classical
  unfold boxCoeff
  refine Finset.card_bij (fun K hK =>
      let pts : Multiset ℕ :=
        ((Finset.univ : Finset (Fin p)).val.map fun j => (K.1.orderEmbOfFin K.2 j).1 - j.1).filter (· > 0)
      have hpos : ∀ {a}, a ∈ pts → 0 < a := fun ha => (Multiset.mem_filter.mp ha).2
      have hsum : pts.sum = D := by
        have h1 : pts.sum = (((Finset.univ : Finset (Fin p)).val.map fun j => (K.1.orderEmbOfFin K.2 j).1 - j.1)).sum := by
          have h0 : ∀ m : Multiset ℕ, (m.filter (· > 0)).sum = m.sum := fun m => by
            induction m using Multiset.induction_on with
            | empty => simp
            | cons x s ih =>
              rw [Multiset.filter_cons]; split_ifs with hx
              · simp [ih]
              · have hx0 : x = 0 := by omega
                simp [hx0, ih]
          exact h0 _
        rw [h1]
        change ∑ j : Fin p, ((K.1.orderEmbOfFin K.2 j).1 - j.1) = D
        have hle : ∀ j : Fin p, j.1 ≤ (K.1.orderEmbOfFin K.2 j).1 :=
          strictMono_ge_val (K.1.orderEmbOfFin K.2).strictMono
        have hadd : ∑ j : Fin p, ((K.1.orderEmbOfFin K.2 j).1 - j.1) + ∑ j : Fin p, j.1 =
            ∑ j : Fin p, (K.1.orderEmbOfFin K.2 j).1 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hle j)
        have hKsum : ∑ j : Fin p, (K.1.orderEmbOfFin K.2 j).1 = ∑ x ∈ K.1, x.1 := by
          refine Finset.sum_bij (fun j _ => K.1.orderEmbOfFin K.2 j)
            (fun j _ => Finset.orderEmbOfFin_mem K.1 K.2 j)
            (fun _ _ _ _ h => (K.1.orderEmbOfFin K.2).injective h)
            (fun x hx => by
              have hm : x ∈ Set.range (K.1.orderEmbOfFin K.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
              obtain ⟨j, rfl⟩ := hm; exact ⟨j, Finset.mem_univ j, rfl⟩)
            (fun _ _ => rfl)
        rw [sum_fin_val p, hKsum] at hadd
        have hdeg : degSubFin K = D := (Finset.mem_filter.mp hK).2
        have hge := sum_subFin_ge K
        simp only [degSubFin] at hdeg; omega
      (⟨pts, hpos, hsum⟩ : Nat.Partition D))
    ?_ ?_ ?_
  · intro K hK
    dsimp only
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · dsimp only
      refine (Multiset.card_le_card (Multiset.filter_le (· > 0) _)).trans ?_
      simp [Fintype.card_fin]
    · intro x hx
      dsimp only at hx
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_filter.mp hx).1
      -- Since `K.orderEmb` is strictly monotone into `Fin (2*p + 1)`, `K.orderEmb j + (p - 1 - j) ≤ 2*p`, so `K.orderEmb j - j ≤ p + 1`!
      have htop : ∀ (a b : Fin p), a ≤ b → b.1 - a.1 ≤ (K.1.orderEmbOfFin K.2 b).1 - (K.1.orderEmbOfFin K.2 a).1 := by
        intro a b hab
        have hstep : ∀ d (i : Fin p) (hi : i.1 + d < p),
            (K.1.orderEmbOfFin K.2 i).1 + d ≤ (K.1.orderEmbOfFin K.2 ⟨i.1 + d, hi⟩).1 := by
          intro d
          induction d with
          | zero => intro i _; simp
          | succ d ih =>
            intro i hi
            have h1 := ih i (by omega)
            have h2 : (K.1.orderEmbOfFin K.2 ⟨i.1 + d, by omega⟩).1 < (K.1.orderEmbOfFin K.2 ⟨i.1 + (d + 1), hi⟩).1 :=
              (K.1.orderEmbOfFin K.2).strictMono (Fin.lt_def.mpr (by dsimp only; omega))
            omega
        have := hstep (b.1 - a.1) a (by omega)
        have heq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin p) = b := Fin.ext (by dsimp only; omega)
        rw [heq] at this; omega
      have hlast := htop j ⟨p - 1, by have := j.2; omega⟩ (by simp [Fin.le_def]; have := j.2; omega)
      dsimp only at hlast
      have hlt := (K.1.orderEmbOfFin K.2 ⟨p - 1, by have := j.2; omega⟩).2
      have hle := (K.1.orderEmbOfFin K.2).monotone (show j ≤ ⟨p - 1, by have := j.2; omega⟩ by simp [Fin.le_def]; have := j.2; omega)
      have hj := j.2
      omega
  · intro K₁ hK₁ K₂ hK₂ hEq
    -- Monotone sequence `f j = (K.orderEmb j).1 - j.1` is uniquely recovered from its nonzero multiset (pad with zeros on the left!).
    have hmono : ∀ (K : SubFin (2 * p + 1) p), Monotone (fun j : Fin p => (K.1.orderEmbOfFin K.2 j).1 - j.1) := by
      intro K a b hab
      have hstep : ∀ d (i : Fin p) (hi : i.1 + d < p),
          (K.1.orderEmbOfFin K.2 i).1 + d ≤ (K.1.orderEmbOfFin K.2 ⟨i.1 + d, hi⟩).1 := by
        intro d
        induction d with
        | zero => intro i _; simp
        | succ d ih =>
          intro i hi
          have h1 := ih i (by omega)
          have h2 : (K.1.orderEmbOfFin K.2 ⟨i.1 + d, by omega⟩).1 < (K.1.orderEmbOfFin K.2 ⟨i.1 + (d + 1), hi⟩).1 :=
            (K.1.orderEmbOfFin K.2).strictMono (Fin.lt_def.mpr (by dsimp only; omega))
          omega
      have h1 := hstep (b.1 - a.1) a (by omega)
      have heq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin p) = b := Fin.ext (by dsimp only; omega)
      rw [heq] at h1
      have hge := strictMono_ge_val (K.1.orderEmbOfFin K.2).strictMono
      have hge_a := hge a; have hge_b := hge b
      dsimp only
      have hab' : a.1 ≤ b.1 := hab
      omega
    have hparts_eq : ((Finset.univ : Finset (Fin p)).val.map fun j => (K₁.1.orderEmbOfFin K₁.2 j).1 - j.1).filter (· > 0) =
        ((Finset.univ : Finset (Fin p)).val.map fun j => (K₂.1.orderEmbOfFin K₂.2 j).1 - j.1).filter (· > 0) :=
      congrArg Nat.Partition.parts hEq
    -- Two multisets of length `p` with the same positive elements have the same number of zeros, hence are equal as multisets!
    have hmult_eq : ((Finset.univ : Finset (Fin p)).val.map fun j => (K₁.1.orderEmbOfFin K₁.2 j).1 - j.1) =
        ((Finset.univ : Finset (Fin p)).val.map fun j => (K₂.1.orderEmbOfFin K₂.2 j).1 - j.1) := by
      have hsplit : ∀ m : Multiset ℕ, m = m.filter (· > 0) + Multiset.replicate (m.card - (m.filter (· > 0)).card) 0 := fun m => by
        have h1 : m = m.filter (· > 0) + m.filter (fun x => ¬ x > 0) := (Multiset.filter_add_not (· > 0) m).symm
        have h2 : m.filter (fun x => ¬ x > 0) = Multiset.replicate (m.filter (fun x => ¬ x > 0)).card 0 := by
          rw [Multiset.eq_replicate]
          exact ⟨rfl, fun x hx => by have := (Multiset.mem_filter.mp hx).2; omega⟩
        have h3 : (m.filter (fun x => ¬ x > 0)).card = m.card - (m.filter (· > 0)).card := by
          have hc := congrArg Multiset.card h1; rw [Multiset.card_add] at hc; omega
        conv_lhs => rw [h1, h2, h3]
      let m1 : Multiset ℕ := (Finset.univ : Finset (Fin p)).val.map fun j => (K₁.1.orderEmbOfFin K₁.2 j).1 - j.1
      let m2 : Multiset ℕ := (Finset.univ : Finset (Fin p)).val.map fun j => (K₂.1.orderEmbOfFin K₂.2 j).1 - j.1
      have hc1 : m1.card = p := by simp [m1]
      have hc2 : m2.card = p := by simp [m2]
      change m1 = m2
      rw [hsplit m1, hsplit m2, hc1, hc2]
      exact congrArg (fun t => t + Multiset.replicate (p - t.card) 0) hparts_eq
    -- Two monotone functions on `Fin p` generating the same multiset are equal (compare their sorted lists)!
    have hsort : ∀ (f : Fin p → ℕ), Monotone f →
        ((Finset.univ : Finset (Fin p)).val.map f).sort (· ≤ ·) = List.ofFn f := by
      intro f hf
      have hperm : (((Finset.univ : Finset (Fin p)).val.map f).sort (· ≤ ·)).Perm (List.ofFn f) := by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
        have hfin : (List.ofFn (id : Fin p → Fin p) : Multiset (Fin p)) = (Finset.univ : Finset (Fin p)).val := by
          ext x
          have hcnt : Multiset.count x (Finset.univ : Finset (Fin p)).val = 1 := by
            have hle := Multiset.nodup_iff_count_le_one.mp (Finset.univ : Finset (Fin p)).nodup x
            have hpos := Multiset.count_pos.mpr (Finset.mem_univ x)
            omega
          rw [Multiset.coe_count, (List.nodup_ofFn.mpr Function.injective_id).count,
            if_pos (by simp [List.mem_ofFn]), hcnt]
        rw [show List.ofFn f = (List.ofFn (id : Fin p → Fin p)).map f by simp [List.map_ofFn],
          ← Multiset.map_coe, hfin]
      exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
        (Multiset.pairwise_sort _ _)
        (List.pairwise_ofFn.mpr fun a b hab => hf (le_of_lt hab)) hperm
    have hl_eq : List.ofFn (fun j : Fin p => (K₁.1.orderEmbOfFin K₁.2 j).1 - j.1) =
        List.ofFn (fun j : Fin p => (K₂.1.orderEmbOfFin K₂.2 j).1 - j.1) := by
      rw [← hsort _ (hmono K₁), ← hsort _ (hmono K₂), hmult_eq]
    have hf_eq : ∀ j : Fin p, K₁.1.orderEmbOfFin K₁.2 j = K₂.1.orderEmbOfFin K₂.2 j := fun j => by
      have h1 := congrArg (fun l : List ℕ => l[j.1]?) hl_eq
      simp only [List.getElem?_ofFn, j.2, ↓reduceDIte, Option.some.injEq, Fin.eta] at h1
      have hge1 := strictMono_ge_val (K₁.1.orderEmbOfFin K₁.2).strictMono j
      have hge2 := strictMono_ge_val (K₂.1.orderEmbOfFin K₂.2).strictMono j
      exact Fin.ext (by omega)
    apply Subtype.ext; ext x
    change x ∈ (K₁.1 : Set (Fin (2 * p + 1))) ↔ x ∈ (K₂.1 : Set (Fin (2 * p + 1)))
    rw [← Finset.range_orderEmbOfFin K₁.1 K₁.2, ← Finset.range_orderEmbOfFin K₂.1 K₂.2]
    simp only [Set.mem_range, hf_eq]
  · intro lam hlam
    have ⟨hcard, hmax⟩ := (Finset.mem_filter.mp hlam).2
    -- Sort `lam.parts` increasingly, pad with `p - lam.parts.card` zeros on the left, and add `j` to get `K : SubFin (2p+1) p`!
    let L : List ℕ := List.replicate (p - lam.parts.card) 0 ++ lam.parts.sort (· ≤ ·)
    have hL_len : L.length = p := by
      simp only [L, List.length_append, List.length_replicate, Multiset.length_sort]; omega
    have hL_sorted : L.Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), Multiset.pairwise_sort _ _, fun a ha b _ => ?_⟩
      rw [List.mem_replicate.mp ha |>.2]; exact Nat.zero_le b
    have hL_le : ∀ x ∈ L, x ≤ p + 1 := fun x hx => by
      rcases List.mem_append.mp hx with h0 | h1
      · rw [(List.mem_replicate.mp h0).2]; exact Nat.zero_le _
      · exact hmax x ((Multiset.mem_sort _).mp h1)
    let f : Fin p → Fin (2 * p + 1) := fun j =>
      ⟨L.get ⟨j.1, hL_len.symm ▸ j.2⟩ + j.1, by
        have h1 := hL_le _ (List.get_mem L ⟨j.1, hL_len.symm ▸ j.2⟩)
        have := j.2; omega⟩
    have hf_sm : StrictMono f := fun a b hab => by
      change L.get ⟨a.1, _⟩ + a.1 < L.get ⟨b.1, _⟩ + b.1
      have hle : L.get ⟨a.1, hL_len.symm ▸ a.2⟩ ≤ L.get ⟨b.1, hL_len.symm ▸ b.2⟩ :=
        List.pairwise_iff_get.mp hL_sorted ⟨a.1, hL_len.symm ▸ a.2⟩ ⟨b.1, hL_len.symm ▸ b.2⟩ hab
      have : a.1 < b.1 := hab
      omega
    let K : SubFin (2 * p + 1) p :=
      ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf_sm.injective, Finset.card_univ, Fintype.card_fin]⟩
    have hK_ord : ∀ j : Fin p, K.1.orderEmbOfFin K.2 j = f j := fun j =>
      (congrFun (Finset.orderEmbOfFin_unique K.2 (fun j => Finset.mem_image_of_mem f (Finset.mem_univ j)) hf_sm) j).symm
    have hsum_L : L.sum = D := by
      simp only [L, List.sum_append, List.sum_replicate, smul_eq_mul, mul_zero, zero_add]
      have hs : (lam.parts.sort (· ≤ ·)).sum = lam.parts.sum := by rw [← Multiset.sum_coe, Multiset.sort_eq]
      rw [hs]; exact lam.parts_sum
    have hsum_f : ∑ j : Fin p, (f j).1 = D + p * (p - 1) / 2 := by
      have h1 : ∑ j : Fin p, (f j).1 = (∑ j : Fin p, L.get ⟨j.1, hL_len.symm ▸ j.2⟩) + ∑ j : Fin p, j.1 := by
        rw [← Finset.sum_add_distrib]
      have h2 : ∑ j : Fin p, L.get ⟨j.1, hL_len.symm ▸ j.2⟩ = L.sum := by
        rw [← List.sum_ofFn]; congr 1
        refine List.ext_get (by simp [hL_len]) fun i h1 h2 => by simp
      rw [h1, h2, hsum_L, sum_fin_val p]
    refine ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ K, ?_⟩, Nat.Partition.ext ?_⟩
    · unfold degSubFin
      change (∑ x ∈ Finset.univ.image f, x.1) - p * (p - 1) / 2 = D
      rw [Finset.sum_image (fun _ _ _ _ h => hf_sm.injective h), hsum_f, Nat.add_sub_cancel]
    · simp_rw [hK_ord]
      have hsub_f : (fun j : Fin p => (f j).1 - j.1) = fun j : Fin p => L.get ⟨j.1, hL_len.symm ▸ j.2⟩ := by
        funext j; simp [f]
      rw [hsub_f]
      have hmult : ((Finset.univ : Finset (Fin p)).val.map fun j => L.get ⟨j.1, hL_len.symm ▸ j.2⟩) = (L : Multiset ℕ) := by
        have hfin : (List.ofFn (id : Fin p → Fin p) : Multiset (Fin p)) = (Finset.univ : Finset (Fin p)).val := by
          ext x
          have hcnt : Multiset.count x (Finset.univ : Finset (Fin p)).val = 1 := by
            have hle := Multiset.nodup_iff_count_le_one.mp (Finset.univ : Finset (Fin p)).nodup x
            have hpos := Multiset.count_pos.mpr (Finset.mem_univ x)
            omega
          rw [Multiset.coe_count, (List.nodup_ofFn.mpr Function.injective_id).count,
            if_pos (by simp [List.mem_ofFn]), hcnt]
        rw [← hfin, Multiset.map_coe, List.map_ofFn]
        congr 1
        exact List.ext_get (by simp [hL_len]) fun i h1 h2 => by simp
      rw [hmult]
      rw [show (L : Multiset ℕ) = ((List.replicate (p - lam.parts.card) 0 : List ℕ) : Multiset ℕ) +
          ((lam.parts.sort (· ≤ ·) : List ℕ) : Multiset ℕ) from rfl,
        Multiset.filter_add, Multiset.sort_eq]
      have hrep0 : ((List.replicate (p - lam.parts.card) 0 : List ℕ) : Multiset ℕ).filter (· > 0) = 0 := by
        rw [Multiset.filter_eq_nil]; intro x hx
        have := (List.mem_replicate.mp (Multiset.mem_coe.mp hx)).2; omega
      have hpos_all : lam.parts.filter (· > 0) = lam.parts := by
        rw [Multiset.filter_eq_self]; intro x hx; exact lam.parts_pos hx
      rw [hrep0, zero_add, hpos_all]

/-- **Theorem 3.12(3c) (Exact Ferrers-diagram exclusion for `b_D` and `S(p)`).** -/
theorem theorem_3_12_ferrers_exclusion (p D : ℕ) :
    (Fintype.card (Nat.Partition D) : ℤ) -
      (∑ j ∈ Finset.range (D - p), (Fintype.card (Nat.Partition j) : ℤ)) -
      (∑ j ∈ Finset.range (D - p - 1), (Fintype.card (Nat.Partition j) : ℤ)) ≤
    (boxCoeff p D : ℤ) := by
  classical
  rw [boxCoeff_eq_card_boxPartitions]
  -- Count the complement of box partitions inside `Nat.Partition D` via union of two sets:
  -- `A := {lam | lam.parts.card ≥ p + 1}` and `B := {lam | ∃ x ∈ lam.parts, x ≥ p + 2}`!
  let A : Finset (Nat.Partition D) := Finset.univ.filter fun lam => p + 1 ≤ lam.parts.card
  let B : Finset (Nat.Partition D) := Finset.univ.filter fun lam => ∃ x ∈ lam.parts, p + 2 ≤ x
  have hcov : Fintype.card (Nat.Partition D) ≤
      ((Finset.univ : Finset (Nat.Partition D)).filter fun lam => lam.parts.card ≤ p ∧ ∀ x ∈ lam.parts, x ≤ p + 1).card +
        A.card + B.card := by
    have hun : (Finset.univ : Finset (Nat.Partition D)) =
        ((Finset.univ : Finset (Nat.Partition D)).filter fun lam => lam.parts.card ≤ p ∧ ∀ x ∈ lam.parts, x ≤ p + 1) ∪ (A ∪ B) := by
      ext lam; simp only [A, B, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      by_cases h1 : lam.parts.card ≤ p
      · by_cases h2 : ∀ x ∈ lam.parts, x ≤ p + 1
        · exact Or.inl ⟨h1, h2⟩
        · push_neg at h2; obtain ⟨x, hx, hgt⟩ := h2; exact Or.inr (Or.inr ⟨x, hx, by omega⟩)
      · exact Or.inr (Or.inl (by omega))
    calc Fintype.card (Nat.Partition D) = (Finset.univ : Finset (Nat.Partition D)).card := rfl
      _ ≤ ((Finset.univ : Finset (Nat.Partition D)).filter fun lam => lam.parts.card ≤ p ∧ ∀ x ∈ lam.parts, x ≤ p + 1).card +
            (A ∪ B).card := (congrArg Finset.card hun).le.trans (Finset.card_union_le _ _)
      _ ≤ _ := by have := Finset.card_union_le A B; omega
  -- Bound `A.card ≤ ∑ j ∈ range (D - p), p(j)` by subtracting `1` from every part of `lam`!
  have hA_le : A.card ≤ ∑ j ∈ Finset.range (D - p), Fintype.card (Nat.Partition j) := by
    let T := (Finset.range (D - p)).sigma fun j => (Finset.univ : Finset (Nat.Partition j))
    have hT_card : T.card = ∑ j ∈ Finset.range (D - p), Fintype.card (Nat.Partition j) := by
      rw [Finset.card_sigma]; rfl
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn (fun lam =>
        let j := D - lam.parts.card
        let pts := (lam.parts.map (· - 1)).filter (· > 0)
        have hpos : ∀ {a}, a ∈ pts → 0 < a := fun ha => (Multiset.mem_filter.mp ha).2
        have hsum : pts.sum = j := by
          have h0 : ∀ m : Multiset ℕ, (m.filter (· > 0)).sum = m.sum := fun m => by
            induction m using Multiset.induction_on with
            | empty => simp
            | cons x s ih =>
              rw [Multiset.filter_cons]
              split_ifs with hx
              · simp [ih]
              · have hx0 : x = 0 := by omega
                simp [hx0, ih]
          rw [h0]
          have hadd : (lam.parts.map (· - 1)).sum + lam.parts.card = lam.parts.sum := by
            have hgen : ∀ m : Multiset ℕ, (∀ x ∈ m, 1 ≤ x) → (m.map (· - 1)).sum + m.card = m.sum := fun m => by
              induction m using Multiset.induction_on with
              | empty => intro _; simp
              | cons x s ih =>
                intro hm
                have hx := hm x (by simp)
                have hs := ih fun y hy => hm y (Multiset.mem_cons_of_mem hy)
                simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; omega
            exact hgen lam.parts fun x hx => lam.parts_pos hx
          rw [lam.parts_sum] at hadd; omega
        (⟨j, ⟨pts, hpos, hsum⟩⟩ : Σ j : ℕ, Nat.Partition j)) ?_ ?_
    · intro lam hlam
      have hge : p + 1 ≤ lam.parts.card := (Finset.mem_filter.mp (Finset.mem_coe.mp hlam)).2
      have hle_D : lam.parts.card ≤ D := by
        have h1 : ∀ m : Multiset ℕ, (∀ x ∈ m, 1 ≤ x) → m.card ≤ m.sum := fun m => by
          induction m using Multiset.induction_on with
          | empty => intro _; simp
          | cons x s ih =>
            intro hm; have hx := hm x (by simp)
            have hs := ih fun y hy => hm y (Multiset.mem_cons_of_mem hy)
            simp only [Multiset.card_cons, Multiset.sum_cons]; omega
        have hle := h1 lam.parts fun x hx => lam.parts_pos hx
        rw [lam.parts_sum] at hle; exact hle
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩)
      dsimp only; omega
    · intro lam₁ _ lam₂ _ hEq
      have hle1 : lam₁.parts.card ≤ D := by
        have hgen : ∀ m : Multiset ℕ, (∀ x ∈ m, 1 ≤ x) → m.card ≤ m.sum := fun m => by
          induction m using Multiset.induction_on with
          | empty => intro _; simp
          | cons x s ih => intro hm; simp only [Multiset.card_cons, Multiset.sum_cons]; have := hm x (by simp); have := ih fun y hy => hm y (Multiset.mem_cons_of_mem hy); omega
        have hle := hgen lam₁.parts fun x hx => lam₁.parts_pos hx
        rw [lam₁.parts_sum] at hle; exact hle
      have hle2 : lam₂.parts.card ≤ D := by
        have hgen : ∀ m : Multiset ℕ, (∀ x ∈ m, 1 ≤ x) → m.card ≤ m.sum := fun m => by
          induction m using Multiset.induction_on with
          | empty => intro _; simp
          | cons x s ih => intro hm; simp only [Multiset.card_cons, Multiset.sum_cons]; have := hm x (by simp); have := ih fun y hy => hm y (Multiset.mem_cons_of_mem hy); omega
        have hle := hgen lam₂.parts fun x hx => lam₂.parts_pos hx
        rw [lam₂.parts_sum] at hle; exact hle
      have hj_eq : D - lam₁.parts.card = D - lam₂.parts.card := congrArg Sigma.fst hEq
      have hcard_eq : lam₁.parts.card = lam₂.parts.card := by omega
      have hpts_eq : (lam₁.parts.map (· - 1)).filter (· > 0) = (lam₂.parts.map (· - 1)).filter (· > 0) := by
        have hval : ∀ (z₁ z₂ : Σ j : ℕ, Nat.Partition j), z₁ = z₂ → z₁.2.parts = z₂.2.parts := fun _ _ h => by subst h; rfl
        exact hval _ _ hEq
      -- Reconstruct `lam.parts` from `(lam.parts.card, (lam.parts.map (· - 1)).filter (· > 0))`!
      have hrec : ∀ lam : Nat.Partition D,
          lam.parts = ((lam.parts.map (· - 1)).filter (· > 0)).map (· + 1) +
            Multiset.replicate (lam.parts.card - ((lam.parts.map (· - 1)).filter (· > 0)).card) 1 := fun lam => by
        have h1 : lam.parts = lam.parts.filter (· ≥ 2) + lam.parts.filter (fun x => ¬ x ≥ 2) :=
          (Multiset.filter_add_not (· ≥ 2) lam.parts).symm
        have h2 : ((lam.parts.map (· - 1)).filter (· > 0)).map (· + 1) = lam.parts.filter (· ≥ 2) := by
          have hgen : ∀ m : Multiset ℕ, ((m.map (· - 1)).filter (· > 0)).map (· + 1) = m.filter (· ≥ 2) := fun m => by
            induction m using Multiset.induction_on with
            | empty => simp
            | cons x s ih =>
              rw [Multiset.map_cons, Multiset.filter_cons, Multiset.filter_cons]
              by_cases hx : 2 ≤ x
              · rw [if_pos (by omega), if_pos hx, Multiset.map_add, Multiset.map_singleton, show x - 1 + 1 = x by omega, ih]
              · rw [if_neg (by omega), if_neg hx, zero_add, zero_add, ih]
          exact hgen lam.parts
        have h3 : lam.parts.filter (fun x => ¬ x ≥ 2) = Multiset.replicate (lam.parts.filter (fun x => ¬ x ≥ 2)).card 1 := by
          rw [Multiset.eq_replicate]
          exact ⟨rfl, fun x hx => by
            have ⟨hxm, hlt⟩ := Multiset.mem_filter.mp hx
            have hpos := lam.parts_pos hxm; omega⟩
        have h4 : (lam.parts.filter (fun x => ¬ x ≥ 2)).card =
            lam.parts.card - ((lam.parts.map (· - 1)).filter (· > 0)).card := by
          have hc := congrArg Multiset.card h1
          have hc2 := congrArg Multiset.card h2
          rw [Multiset.card_map] at hc2
          rw [Multiset.card_add, ← hc2] at hc; omega
        conv_lhs => rw [h1, ← h2, h3, h4]
      exact Nat.Partition.ext (by rw [hrec lam₁, hrec lam₂, hcard_eq, hpts_eq])
  -- Bound `B.card ≤ ∑ j ∈ range (D - p - 1), p(j)` by removing the maximum part `x ≥ p + 2`!
  have hB_le : B.card ≤ ∑ j ∈ Finset.range (D - p - 1), Fintype.card (Nat.Partition j) := by
    let T := (Finset.range (D - p - 1)).sigma fun j => (Finset.univ : Finset (Nat.Partition j))
    have hT_card : T.card = ∑ j ∈ Finset.range (D - p - 1), Fintype.card (Nat.Partition j) := by
      rw [Finset.card_sigma]; rfl
    rw [← hT_card]
    -- Map each `lam ∈ B` to `⟨D - max_part, lam.parts.erase max_part⟩`!
    let maxPart (lam : Nat.Partition D) : ℕ :=
      if h : lam.parts.toFinset.Nonempty then lam.parts.toFinset.max' h else 0
    have hmax_mem : ∀ lam ∈ B, maxPart lam ∈ lam.parts ∧ p + 2 ≤ maxPart lam := fun lam hlam => by
      obtain ⟨x, hx, hxp⟩ := (Finset.mem_filter.mp hlam).2
      have hne : lam.parts.toFinset.Nonempty := ⟨x, Multiset.mem_toFinset.mpr hx⟩
      have hmem : maxPart lam ∈ lam.parts := by
        simp only [maxPart, hne, ↓reduceDIte]
        exact Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)
      have hge : x ≤ maxPart lam := by
        simp only [maxPart, hne, ↓reduceDIte]
        exact Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx)
      exact ⟨hmem, le_trans hxp hge⟩
    refine Finset.card_le_card_of_injOn (fun lam =>
        if hlam : lam ∈ B then
          let x := maxPart lam
          have hx : x ∈ lam.parts := (hmax_mem lam hlam).1
          have hx_le : x ≤ D := by
            have := Multiset.le_sum_of_mem hx; rw [lam.parts_sum] at this; exact this
          ⟨D - x, ⟨lam.parts.erase x,
            fun ha => lam.parts_pos (Multiset.mem_of_mem_erase ha),
            by
              have hadd := congrArg Multiset.sum (Multiset.cons_erase hx)
              rw [Multiset.sum_cons, lam.parts_sum] at hadd; omega⟩⟩
        else ⟨0, ⟨0, by simp, rfl⟩⟩) ?_ ?_
    · intro lam hlam
      have hlamB : lam ∈ B := Finset.mem_coe.mp hlam
      simp only [hlamB, ↓reduceDIte]
      have ⟨hx, hxp⟩ := hmax_mem lam hlamB
      have hx_le : maxPart lam ≤ D := by
        have := Multiset.le_sum_of_mem hx; rw [lam.parts_sum] at this; exact this
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩)
      dsimp only; omega
    · intro lam₁ h1 lam₂ h2 hEq
      have h1B : lam₁ ∈ B := Finset.mem_coe.mp h1
      have h2B : lam₂ ∈ B := Finset.mem_coe.mp h2
      simp only [h1B, h2B, ↓reduceDIte] at hEq
      have ⟨hx1, _⟩ := hmax_mem lam₁ h1B
      have ⟨hx2, _⟩ := hmax_mem lam₂ h2B
      have hle1 : maxPart lam₁ ≤ D := by have := Multiset.le_sum_of_mem hx1; rw [lam₁.parts_sum] at this; exact this
      have hle2 : maxPart lam₂ ≤ D := by have := Multiset.le_sum_of_mem hx2; rw [lam₂.parts_sum] at this; exact this
      have hj_eq : D - maxPart lam₁ = D - maxPart lam₂ := congrArg Sigma.fst hEq
      have hx_eq : maxPart lam₁ = maxPart lam₂ := by omega
      have her_eq : lam₁.parts.erase (maxPart lam₁) = lam₂.parts.erase (maxPart lam₂) := by
        have hval : ∀ (z₁ z₂ : Σ j : ℕ, Nat.Partition j), z₁ = z₂ → z₁.2.parts = z₂.2.parts := fun _ _ h => by subst h; rfl
        exact hval _ _ hEq
      exact Nat.Partition.ext (by rw [← Multiset.cons_erase hx1, ← Multiset.cons_erase hx2, her_eq, hx_eq])
  have hcov_z : (Fintype.card (Nat.Partition D) : ℤ) ≤
      (((Finset.univ : Finset (Nat.Partition D)).filter fun lam => lam.parts.card ≤ p ∧ ∀ x ∈ lam.parts, x ≤ p + 1).card : ℤ) +
        (A.card : ℤ) + (B.card : ℤ) := by exact_mod_cast hcov
  have hA_z : (A.card : ℤ) ≤ ∑ j ∈ Finset.range (D - p), (Fintype.card (Nat.Partition j) : ℤ) := by exact_mod_cast hA_le
  have hB_z : (B.card : ℤ) ≤ ∑ j ∈ Finset.range (D - p - 1), (Fintype.card (Nat.Partition j) : ℤ) := by exact_mod_cast hB_le
  linarith

/-- Partial-sum telescoping of `boxLowerBound p` paired with Ferrers exclusion:
for every `p ≥ 1` and `D ≤ p * (p + 1)`, `S(p) ≥ p(D) - 3 ∑_{j < D - p} p(j)`. -/
theorem boxLowerBound_ge_partition_minus_tail {p D : ℕ} (hp : 1 ≤ p) (hD : D ≤ p * (p + 1)) :
    (Fintype.card (Nat.Partition D) : ℤ) -
      3 * ∑ j ∈ Finset.range (D - p), (Fintype.card (Nat.Partition j) : ℤ) ≤
    (boxLowerBound p : ℤ) := by
  -- Step 1: `boxLowerBound p ≥ ∑ d ∈ range (D + 1), boxSlack p d`!
  have hge_part : ∑ d ∈ Finset.range (D + 1), boxSlack p d ≤ (boxLowerBound p : ℤ) := by
    unfold boxLowerBound
    push_cast
    calc ∑ d ∈ Finset.range (D + 1), boxSlack p d
        ≤ ∑ d ∈ Finset.range (D + 1), ((boxSlack p d).toNat : ℤ) :=
          Finset.sum_le_sum fun d _ => Int.self_le_toNat _
      _ ≤ ∑ d ∈ Finset.range (p * (p + 1) + 1), ((boxSlack p d).toNat : ℤ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => Int.natCast_nonneg _
  -- Step 2: Telescope `∑_{d=0}^D (b_d - b_{d-1}) = b_D`!
  have htele : ∑ d ∈ Finset.range (D + 1), boxSlack p d =
      (boxCoeff p D : ℤ) - ∑ j ∈ Finset.range (D - p - 1), (boxCoeff p j : ℤ) := by
    have h1_all : ∀ m : ℕ, ∑ d ∈ Finset.range (m + 1),
        ((boxCoeff p d : ℤ) - if 1 ≤ d then (boxCoeff p (d - 1) : ℤ) else 0) = (boxCoeff p m : ℤ) := fun m => by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        simp
    have h1 := h1_all D
    have h2 : ∑ d ∈ Finset.range (D + 1), (if p + 2 ≤ d then (boxCoeff p (d - p - 2) : ℤ) else 0) =
        ∑ j ∈ Finset.range (D - p - 1), (boxCoeff p j : ℤ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun d _ => d - p - 2) ?_ ?_ ?_ ?_
      · intro d hd
        dsimp only
        have ⟨h1, h2⟩ := Finset.mem_filter.mp hd
        have := Finset.mem_range.mp h1
        exact Finset.mem_range.mpr (by omega)
      · intro d₁ h₁ d₂ h₂ hEq
        dsimp only at hEq
        have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega
      · intro j hj
        have := Finset.mem_range.mp hj
        exact ⟨j + p + 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by dsimp only; omega⟩
      · intro _ _; rfl
    have hsplit : ∑ d ∈ Finset.range (D + 1), boxSlack p d =
        (∑ d ∈ Finset.range (D + 1), ((boxCoeff p d : ℤ) - if 1 ≤ d then (boxCoeff p (d - 1) : ℤ) else 0)) -
        ∑ d ∈ Finset.range (D + 1), (if p + 2 ≤ d then (boxCoeff p (d - p - 2) : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]; rfl
    rw [hsplit, h1, h2]
  -- Step 3: `boxCoeff p j ≤ p(j)` for all `j` and `D - p - 1 ≤ D - p`!
  have hle_p : ∀ j, (boxCoeff p j : ℤ) ≤ (Fintype.card (Nat.Partition j) : ℤ) := fun j => by
    rw [boxCoeff_eq_card_boxPartitions]; exact_mod_cast Finset.card_filter_le _ _
  have htail1 : ∑ j ∈ Finset.range (D - p - 1), (boxCoeff p j : ℤ) ≤
      ∑ j ∈ Finset.range (D - p), (Fintype.card (Nat.Partition j) : ℤ) :=
    (Finset.sum_le_sum fun j _ => hle_p j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => Int.natCast_nonneg _)
  have htail2 : ∑ j ∈ Finset.range (D - p - 1), (Fintype.card (Nat.Partition j) : ℤ) ≤
      ∑ j ∈ Finset.range (D - p), (Fintype.card (Nat.Partition j) : ℤ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => Int.natCast_nonneg _
  have hferr := theorem_3_12_ferrers_exclusion p D
  linarith

/-- Geometric-series upper bound on `∑_{j ≤ M} exp(C * √j)`. -/
private lemma geom_sum_exp_sqrt {C : ℝ} (hC_pos : 0 < C) (M : ℕ) (hM : 1 ≤ M) :
    ∑ j ∈ Finset.range (M + 1), Real.exp (C * Real.sqrt (j : ℝ)) ≤
      (1 + 2 * Real.sqrt (M : ℝ) / C) * Real.exp (C * Real.sqrt (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  let r : ℝ := Real.exp (-(C / (2 * Real.sqrt (M : ℝ))))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := by
    rw [Real.exp_lt_one_iff]; exact neg_lt_zero.mpr (div_pos hC_pos (mul_pos (by norm_num) hsqM))
  have hterm : ∀ j ∈ Finset.range (M + 1),
      Real.exp (C * Real.sqrt (j : ℝ)) ≤ r ^ (M - j) * Real.exp (C * Real.sqrt (M : ℝ)) := by
    intro j hj
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsq_le : Real.sqrt (j : ℝ) ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hjM)
    have hdiff_sq : Real.sqrt (M : ℝ) ^ 2 - Real.sqrt (j : ℝ) ^ 2 = ((M - j : ℕ) : ℝ) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt (Nat.cast_nonneg j), Nat.cast_sub hjM]
    have hsq_gap : ((M - j : ℕ) : ℝ) / (2 * Real.sqrt (M : ℝ)) ≤ Real.sqrt (M : ℝ) - Real.sqrt (j : ℝ) := by
      rw [div_le_iff₀ (mul_pos (by norm_num) hsqM)]
      calc ((M - j : ℕ) : ℝ)
          = (Real.sqrt (M : ℝ) - Real.sqrt (j : ℝ)) * (Real.sqrt (M : ℝ) + Real.sqrt (j : ℝ)) := by
            rw [← hdiff_sq]; ring
        _ ≤ (Real.sqrt (M : ℝ) - Real.sqrt (j : ℝ)) * (2 * Real.sqrt (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hsq_le)
    have hexp : C * Real.sqrt (j : ℝ) ≤ -(((M - j : ℕ) : ℝ) * (C / (2 * Real.sqrt (M : ℝ)))) + C * Real.sqrt (M : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsq_gap hC_pos.le
      have h2 : C * (((M - j : ℕ) : ℝ) / (2 * Real.sqrt (M : ℝ))) =
          ((M - j : ℕ) : ℝ) * (C / (2 * Real.sqrt (M : ℝ))) := by ring
      linarith
    calc Real.exp (C * Real.sqrt (j : ℝ))
        ≤ Real.exp (-(((M - j : ℕ) : ℝ) * (C / (2 * Real.sqrt (M : ℝ)))) + C * Real.sqrt (M : ℝ)) :=
          Real.exp_le_exp.mpr hexp
      _ = Real.exp (((M - j : ℕ) : ℝ) * -(C / (2 * Real.sqrt (M : ℝ)))) * Real.exp (C * Real.sqrt (M : ℝ)) := by
          rw [Real.exp_add]; congr 2; ring
      _ = r ^ (M - j) * Real.exp (C * Real.sqrt (M : ℝ)) := by
          rw [← Real.exp_nat_mul]
  have hsum_r : ∑ j ∈ Finset.range (M + 1), r ^ (M - j) ≤ 1 + 2 * Real.sqrt (M : ℝ) / C := by
    have hre : ∑ j ∈ Finset.range (M + 1), r ^ (M - j) = ∑ t ∈ Finset.range (M + 1), r ^ t := by
      refine Finset.sum_bij (fun j _ => M - j)
        (fun j hj => by dsimp only; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun a ha b hb h => by dsimp only at h; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
        (fun t ht => ⟨M - t, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), by dsimp only; have := Finset.mem_range.mp ht; omega⟩)
        (fun _ _ => rfl)
    rw [hre]
    have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
    have hgs : (∑ t ∈ Finset.range (M + 1), r ^ t) * (1 - r) ≤ 1 := by
      rw [geom_sum_mul_neg]; linarith [pow_nonneg hr_pos.le (M + 1)]
    have hle_inv : ∑ t ∈ Finset.range (M + 1), r ^ t ≤ (1 - r)⁻¹ := by
      simpa [one_div] using (le_div_iff₀ h1mr).mpr hgs
    let x : ℝ := C / (2 * Real.sqrt (M : ℝ))
    have hx : 0 < x := div_pos hC_pos (mul_pos (by norm_num) hsqM)
    have hexp_ge : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hr_le : r ≤ (1 + x)⁻¹ := by
      change Real.exp (-x) ≤ (1 + x)⁻¹
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos x) (by linarith)).mpr hexp_ge
    have h1mr_ge : x / (1 + x) ≤ 1 - r := by
      have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [show (1 + x) ≠ 0 by linarith]; ring
      linarith
    have hinv_le : (1 - r)⁻¹ ≤ 1 + 1 / x := by
      have hpos1 : 0 < x / (1 + x) := div_pos hx (by linarith)
      calc (1 - r)⁻¹ ≤ (x / (1 + x))⁻¹ := (inv_le_inv₀ h1mr hpos1).mpr h1mr_ge
        _ = 1 + 1 / x := by field_simp [hx.ne', show (1 + x) ≠ 0 by linarith]; ring
    have h1x : 1 / x = 2 * Real.sqrt (M : ℝ) / C := by simp only [x]; field_simp [hC_pos.ne', hsqM.ne']
    exact hle_inv.trans (h1x ▸ hinv_le)
  calc ∑ j ∈ Finset.range (M + 1), Real.exp (C * Real.sqrt (j : ℝ))
      ≤ ∑ j ∈ Finset.range (M + 1), (r ^ (M - j) * Real.exp (C * Real.sqrt (M : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range (M + 1), r ^ (M - j)) * Real.exp (C * Real.sqrt (M : ℝ)) := by
        rw [← Finset.sum_mul]
    _ ≤ (1 + 2 * Real.sqrt (M : ℝ) / C) * Real.exp (C * Real.sqrt (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum_r (Real.exp_pos _).le

private noncomputable def superpolyDof (a : ℝ) (p : ℕ) : ℕ :=
  Nat.floor (a ^ 2 * (p : ℝ) ^ 2 / (Real.log (p : ℝ)) ^ 2)

private lemma superpoly_eventually_bounds (c₁ c₂ C δ a B₀ ε : ℝ) (N₀ : ℕ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC_pos : 0 < C) (hδ_pos : 0 < δ) (ha_pos : 0 < a)
    (hB₀_nn : 0 ≤ B₀) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in Filter.atTop,
      3 ≤ p ∧
      (1 : ℝ) < Real.log (p : ℝ) ∧
      a ≤ Real.log (p : ℝ) ∧
      (2 : ℝ) ≤ a * (p : ℝ) / Real.log (p : ℝ) ∧
      (max N₀ 2 : ℝ) + (p : ℝ) + 2 ≤ (superpolyDof a p : ℝ) ∧
      2 * (p : ℝ) ≤ (superpolyDof a p : ℝ) ∧
      (superpolyDof a p : ℝ) ≤ (p : ℝ) * ((p : ℝ) + 1) ∧
      Real.log (2 * (superpolyDof a p : ℝ) / c₁) + C ≤ (ε / 4) * ((p : ℝ) / Real.log (p : ℝ)) ∧
      3 * (B₀ / (c₁ / (superpolyDof a p : ℝ) * Real.exp (C * Real.sqrt (superpolyDof a p : ℝ)))) ≤ 1 / 6 ∧
      3 * (c₂ * (superpolyDof a p : ℝ) * Real.exp (C * Real.sqrt ((superpolyDof a p : ℝ) / 2)) /
            (c₁ / (superpolyDof a p : ℝ) * Real.exp (C * Real.sqrt (superpolyDof a p : ℝ)))) ≤ 1 / 6 ∧
      3 * ((4 * c₂ / c₁) * (1 + 2 * a * (p : ℝ) / (C * Real.log (p : ℝ))) *
            Real.exp (-((1 + δ) * Real.log (p : ℝ)))) ≤ 1 / 6 := by
  have hlog_inf : Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt_inf : Filter.Tendsto (fun p : ℕ => Real.sqrt (p : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (max b 0 ^ 2))] with p hp
    have h1 : max b 0 ^ 2 ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hp)
    exact (le_max_left b 0).trans ((Real.sqrt_sq (le_max_right b 0)).symm.trans_le (Real.sqrt_le_sqrt h1))
  have hplog_inf : Filter.Tendsto (fun p : ℕ => (p : ℝ) / Real.log (p : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    have hsqrt : Filter.Tendsto (fun p : ℕ => Real.sqrt (p : ℝ) / 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hsqrt_inf
    filter_upwards [hsqrt.eventually_ge_atTop b, Filter.eventually_ge_atTop 2] with p hp h2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hlog_le : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      have h1 : Real.log (Real.sqrt (p : ℝ)) ≤ Real.sqrt (p : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)).trans (by linarith)
      have h2 : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt (p : ℝ)) := by
        rw [Real.log_sqrt hp_pos.le]; ring
      linarith
    have hge : Real.sqrt (p : ℝ) / 2 ≤ (p : ℝ) / Real.log (p : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hlog_pos]
      calc Real.sqrt (p : ℝ) * Real.log (p : ℝ)
          ≤ Real.sqrt (p : ℝ) * (2 * Real.sqrt (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)
        _ = (p : ℝ) * 2 := by rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, Real.mul_self_sqrt hp_pos.le]; ring
    exact le_trans hp hge
  have hD_inf : Filter.Tendsto (fun p : ℕ => (superpolyDof a p : ℝ)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun p : ℕ => a ^ 2 * ((p : ℝ) / Real.log (p : ℝ)) ^ 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (sq_pos_of_pos ha_pos)
        ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hplog_inf)
    rw [Filter.tendsto_atTop] at h1 ⊢
    intro b
    filter_upwards [h1 (max b 0 + 1), Filter.eventually_ge_atTop 2] with p hp _
    have heq : a ^ 2 * (p : ℝ) ^ 2 / (Real.log (p : ℝ)) ^ 2 = a ^ 2 * ((p : ℝ) / Real.log (p : ℝ)) ^ 2 := by ring
    have hfl := Nat.lt_floor_add_one (a ^ 2 * (p : ℝ) ^ 2 / (Real.log (p : ℝ)) ^ 2)
    have hge : max b 0 + 1 ≤ a ^ 2 * (p : ℝ) ^ 2 / (Real.log (p : ℝ)) ^ 2 := heq ▸ hp
    have : b ≤ max b 0 := le_max_left b 0
    change b ≤ ((Nat.floor (a ^ 2 * (p : ℝ) ^ 2 / (Real.log (p : ℝ)) ^ 2) : ℕ) : ℝ)
    linarith
  have hlog_sq_over_p : Filter.Tendsto (fun p : ℕ => (p : ℝ) / (Real.log (p : ℝ)) ^ 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    have hsqrt : Filter.Tendsto (fun p : ℕ => Real.sqrt (p : ℝ) / 16) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 16) hsqrt_inf
    filter_upwards [hsqrt.eventually_ge_atTop b, Filter.eventually_ge_atTop 2] with p hp _
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    have h4 : Real.log (p : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (p : ℝ)) := by
      have h1 : Real.log (Real.sqrt (Real.sqrt (p : ℝ))) ≤ Real.sqrt (Real.sqrt (p : ℝ)) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hsq_pos)).trans (by linarith)
      have h2 : Real.log (p : ℝ) = 4 * Real.log (Real.sqrt (Real.sqrt (p : ℝ))) := by
        rw [Real.log_sqrt hsq_pos.le, Real.log_sqrt hp_pos.le]; ring
      linarith
    have hsq_log : (Real.log (p : ℝ)) ^ 2 ≤ 16 * Real.sqrt (p : ℝ) := by
      calc (Real.log (p : ℝ)) ^ 2 ≤ (4 * Real.sqrt (Real.sqrt (p : ℝ))) ^ 2 :=
            sq_le_sq' (by linarith) h4
        _ = 16 * Real.sqrt (p : ℝ) := by rw [mul_pow, Real.sq_sqrt hsq_pos.le]; ring
    have hge : Real.sqrt (p : ℝ) / 16 ≤ (p : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hlog_pos)]
      calc Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2
          ≤ Real.sqrt (p : ℝ) * (16 * Real.sqrt (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq_log hsq_pos.le
        _ = (p : ℝ) * 16 := by rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, Real.mul_self_sqrt hp_pos.le]; ring
    exact le_trans hp hge
  have h1 : ∀ᶠ p : ℕ in Filter.atTop, 3 ≤ p := Filter.eventually_ge_atTop 3
  have h2 : ∀ᶠ p : ℕ in Filter.atTop, (1 : ℝ) < Real.log (p : ℝ) := hlog_inf.eventually_gt_atTop 1
  have h3 : ∀ᶠ p : ℕ in Filter.atTop, a ≤ Real.log (p : ℝ) := hlog_inf.eventually_ge_atTop a
  have h4 : ∀ᶠ p : ℕ in Filter.atTop, (2 : ℝ) ≤ a * (p : ℝ) / Real.log (p : ℝ) := by
    filter_upwards [hplog_inf.eventually_ge_atTop (2 / a)] with p hp
    calc (2 : ℝ) = a * (2 / a) := by field_simp [ha_pos.ne']
      _ ≤ a * ((p : ℝ) / Real.log (p : ℝ)) := mul_le_mul_of_nonneg_left hp ha_pos.le
      _ = a * (p : ℝ) / Real.log (p : ℝ) := by ring
  have h5 : ∀ᶠ p : ℕ in Filter.atTop, (max N₀ 2 : ℝ) + (p : ℝ) + 2 ≤ (superpolyDof a p : ℝ) ∧ 2 * (p : ℝ) ≤ (superpolyDof a p : ℝ) := by
    filter_upwards [hlog_sq_over_p.eventually_ge_atTop (3 / a ^ 2), hD_inf.eventually_ge_atTop (2 * ((max N₀ 2 : ℝ) + 3)),
      Filter.eventually_ge_atTop 2] with p hpsq hDbig _
    have hge1 : 3 * (p : ℝ) ≤ a ^ 2 * (p : ℝ) ^ 2 / (Real.log (p : ℝ)) ^ 2 := by
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      calc 3 * (p : ℝ) = a ^ 2 * (p : ℝ) * (3 / a ^ 2) := by field_simp [ha_pos.ne']
        _ ≤ a ^ 2 * (p : ℝ) * ((p : ℝ) / (Real.log (p : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hpsq (by positivity)
        _ = a ^ 2 * (p : ℝ) ^ 2 / (Real.log (p : ℝ)) ^ 2 := by ring
    have hfl := Nat.lt_floor_add_one (a ^ 2 * (p : ℝ) ^ 2 / (Real.log (p : ℝ)) ^ 2)
    have hD_ge : 3 * (p : ℝ) - 1 < (superpolyDof a p : ℝ) := by unfold superpolyDof; linarith
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by assumption : 2 ≤ p)
    exact ⟨by linarith, by linarith⟩
  have h6 : ∀ᶠ p : ℕ in Filter.atTop, (superpolyDof a p : ℝ) ≤ (p : ℝ) * ((p : ℝ) + 1) := by
    filter_upwards [h3, h2] with p ha hlog1
    have hfl : (superpolyDof a p : ℝ) ≤ a ^ 2 * (p : ℝ) ^ 2 / (Real.log (p : ℝ)) ^ 2 :=
      Nat.floor_le (by positivity)
    have hle1 : a ^ 2 / (Real.log (p : ℝ)) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos (by linarith))]
      exact sq_le_sq' (by linarith) ha
    calc (superpolyDof a p : ℝ) ≤ (a ^ 2 / (Real.log (p : ℝ)) ^ 2) * (p : ℝ) ^ 2 := by linarith [show a ^ 2 * (p : ℝ) ^ 2 / (Real.log (p : ℝ)) ^ 2 = (a ^ 2 / (Real.log (p : ℝ)) ^ 2) * (p : ℝ) ^ 2 by ring]
      _ ≤ 1 * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
      _ ≤ (p : ℝ) * ((p : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) p]
  have h7 : ∀ᶠ p : ℕ in Filter.atTop,
      Real.log (2 * (superpolyDof a p : ℝ) / c₁) + C ≤ (ε / 4) * ((p : ℝ) / Real.log (p : ℝ)) := by
    have h0 : Filter.Tendsto (fun p : ℕ => (Real.log (4 / c₁) + 2 * Real.log (p : ℝ) + C) / ((p : ℝ) / Real.log (p : ℝ))) Filter.atTop (nhds 0) := by
      have hinv1 : Filter.Tendsto (fun p : ℕ => ((p : ℝ) / Real.log (p : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hplog_inf
      have hinv2 : Filter.Tendsto (fun p : ℕ => ((p : ℝ) / (Real.log (p : ℝ)) ^ 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hlog_sq_over_p
      have heq : ∀ᶠ p : ℕ in Filter.atTop,
          (Real.log (4 / c₁) + 2 * Real.log (p : ℝ) + C) / ((p : ℝ) / Real.log (p : ℝ)) =
          (Real.log (4 / c₁) + C) * ((p : ℝ) / Real.log (p : ℝ))⁻¹ + 2 * ((p : ℝ) / (Real.log (p : ℝ)) ^ 2)⁻¹ := by
        filter_upwards [h2, h1] with p hlog1 hp3
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
        have hl_pos : (0 : ℝ) < Real.log (p : ℝ) := by linarith
        field_simp [hp_pos.ne', hl_pos.ne']; ring
      refine Filter.Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
      simpa using ((hinv1.const_mul (Real.log (4 / c₁) + C)).add (hinv2.const_mul 2))
    filter_upwards [h0.eventually_le_const (by linarith : (0 : ℝ) < ε / 4), h6, h5, h2, h1] with p hle hDle h5p hlog1 hp3
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hl_pos : (0 : ℝ) < Real.log (p : ℝ) := by linarith
    have hD_pos : (0 : ℝ) < (superpolyDof a p : ℝ) := by linarith [h5p.2]
    have hD2 : 2 * (superpolyDof a p : ℝ) / c₁ ≤ (4 / c₁) * (p : ℝ) ^ 2 := by
      have h1 : (superpolyDof a p : ℝ) ≤ 2 * (p : ℝ) ^ 2 := by nlinarith
      rw [div_le_iff₀ hc₁]
      have : (4 / c₁) * (p : ℝ) ^ 2 * c₁ = 4 * (p : ℝ) ^ 2 := by field_simp [hc₁.ne']
      linarith
    have hlogD : Real.log (2 * (superpolyDof a p : ℝ) / c₁) ≤ Real.log (4 / c₁) + 2 * Real.log (p : ℝ) := by
      calc Real.log (2 * (superpolyDof a p : ℝ) / c₁)
          ≤ Real.log ((4 / c₁) * (p : ℝ) ^ 2) := Real.log_le_log (by positivity) hD2
        _ = Real.log (4 / c₁) + Real.log ((p : ℝ) ^ 2) := Real.log_mul (by positivity) (by positivity)
        _ = Real.log (4 / c₁) + 2 * Real.log (p : ℝ) := by rw [Real.log_pow]; ring
    have hpl_pos : 0 < (p : ℝ) / Real.log (p : ℝ) := div_pos hp_pos hl_pos
    have hmul := (div_le_iff₀ hpl_pos).mp hle
    linarith
  have h8 : ∀ᶠ p : ℕ in Filter.atTop,
      3 * (B₀ / (c₁ / (superpolyDof a p : ℝ) * Real.exp (C * Real.sqrt (superpolyDof a p : ℝ)))) ≤ 1 / 6 := by
    have hbound : ∀ x : ℝ, 0 < x → x / Real.exp (C * Real.sqrt x) ≤ 24 / (C ^ 4 * x) := fun x hx => by
      have hu : 0 < C * Real.sqrt x := mul_pos hC_pos (Real.sqrt_pos.mpr hx)
      have hexp : (C * Real.sqrt x) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp (C * Real.sqrt x) :=
        Real.pow_div_factorial_le_exp (C * Real.sqrt x) hu.le 4
      have h4 : (C * Real.sqrt x) ^ 4 = C ^ 4 * x ^ 2 := by
        rw [mul_pow, show Real.sqrt x ^ 4 = (Real.sqrt x ^ 2) ^ 2 by ring, Real.sq_sqrt hx.le]
      have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [h4, hfac] at hexp
      rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      nlinarith [hx]
    filter_upwards [hD_inf.eventually_ge_atTop (max 1 (3 * B₀ / c₁ * 24 / C ^ 4 * 6))] with p hp
    have hDpos : (0 : ℝ) < (superpolyDof a p : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hp)
    have hb := hbound (superpolyDof a p : ℝ) hDpos
    have heq : B₀ / (c₁ / (superpolyDof a p : ℝ) * Real.exp (C * Real.sqrt (superpolyDof a p : ℝ))) =
        (B₀ / c₁) * ((superpolyDof a p : ℝ) / Real.exp (C * Real.sqrt (superpolyDof a p : ℝ))) := by
      field_simp [hc₁.ne', hDpos.ne', (Real.exp_pos _).ne']
    rw [heq]
    have hge : 3 * B₀ / c₁ * 24 / C ^ 4 * 6 ≤ (superpolyDof a p : ℝ) := le_trans (le_max_right _ _) hp
    have h1 : 3 * ((B₀ / c₁) * ((superpolyDof a p : ℝ) / Real.exp (C * Real.sqrt (superpolyDof a p : ℝ)))) ≤
        3 * ((B₀ / c₁) * (24 / (C ^ 4 * (superpolyDof a p : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (div_nonneg hB₀_nn hc₁.le)) (by norm_num)
    refine h1.trans ?_
    rw [show 3 * ((B₀ / c₁) * (24 / (C ^ 4 * (superpolyDof a p : ℝ)))) = (3 * B₀ / c₁ * 24 / C ^ 4) / (superpolyDof a p : ℝ) by
      field_simp [hc₁.ne', hC_pos.ne', hDpos.ne']]
    rw [div_le_iff₀ hDpos]; linarith
  have h9 : ∀ᶠ p : ℕ in Filter.atTop,
      3 * (c₂ * (superpolyDof a p : ℝ) * Real.exp (C * Real.sqrt ((superpolyDof a p : ℝ) / 2)) /
            (c₁ / (superpolyDof a p : ℝ) * Real.exp (C * Real.sqrt (superpolyDof a p : ℝ)))) ≤ 1 / 6 := by
    let c' : ℝ := C * (1 - 1 / Real.sqrt 2)
    have hc'_pos : 0 < c' := mul_pos hC_pos (by
      have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
      have h2 : 1 / Real.sqrt 2 < 1 := (div_lt_one (by linarith)).mpr h1
      linarith)
    have hbound : ∀ x : ℝ, 0 < x → x ^ 2 / Real.exp (c' * Real.sqrt x) ≤ 720 / (c' ^ 6 * x) := fun x hx => by
      have hu : 0 < c' * Real.sqrt x := mul_pos hc'_pos (Real.sqrt_pos.mpr hx)
      have hexp : (c' * Real.sqrt x) ^ 6 / (Nat.factorial 6 : ℝ) ≤ Real.exp (c' * Real.sqrt x) :=
        Real.pow_div_factorial_le_exp (c' * Real.sqrt x) hu.le 6
      have h6 : (c' * Real.sqrt x) ^ 6 = c' ^ 6 * x ^ 3 := by
        rw [mul_pow, show Real.sqrt x ^ 6 = (Real.sqrt x ^ 2) ^ 3 by ring, Real.sq_sqrt hx.le]
      have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [h6, hfac] at hexp
      rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      nlinarith [sq_pos_of_pos hx]
    filter_upwards [hD_inf.eventually_ge_atTop (max 1 (3 * (c₂ / c₁) * 720 / c' ^ 6 * 6))] with p hp
    have hDpos : (0 : ℝ) < (superpolyDof a p : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hp)
    have hsq2 : Real.sqrt ((superpolyDof a p : ℝ) / 2) = Real.sqrt (superpolyDof a p : ℝ) / Real.sqrt 2 :=
      Real.sqrt_div hDpos.le 2
    have hgap : C * Real.sqrt (superpolyDof a p : ℝ) - C * Real.sqrt ((superpolyDof a p : ℝ) / 2) = c' * Real.sqrt (superpolyDof a p : ℝ) := by
      rw [hsq2]; simp only [c']; ring
    have heq : c₂ * (superpolyDof a p : ℝ) * Real.exp (C * Real.sqrt ((superpolyDof a p : ℝ) / 2)) /
          (c₁ / (superpolyDof a p : ℝ) * Real.exp (C * Real.sqrt (superpolyDof a p : ℝ))) =
        (c₂ / c₁) * ((superpolyDof a p : ℝ) ^ 2 / Real.exp (c' * Real.sqrt (superpolyDof a p : ℝ))) := by
      rw [← hgap, Real.exp_sub]
      field_simp [hc₁.ne', hDpos.ne', (Real.exp_pos _).ne']
    rw [heq]
    have hb := hbound (superpolyDof a p : ℝ) hDpos
    have hge : 3 * (c₂ / c₁) * 720 / c' ^ 6 * 6 ≤ (superpolyDof a p : ℝ) := le_trans (le_max_right _ _) hp
    have h1 : 3 * ((c₂ / c₁) * ((superpolyDof a p : ℝ) ^ 2 / Real.exp (c' * Real.sqrt (superpolyDof a p : ℝ)))) ≤
        3 * ((c₂ / c₁) * (720 / (c' ^ 6 * (superpolyDof a p : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by norm_num)
    refine h1.trans ?_
    rw [show 3 * ((c₂ / c₁) * (720 / (c' ^ 6 * (superpolyDof a p : ℝ)))) = (3 * (c₂ / c₁) * 720 / c' ^ 6) / (superpolyDof a p : ℝ) by
      field_simp [hc₁.ne', hc'_pos.ne', hDpos.ne']]
    rw [div_le_iff₀ hDpos]; linarith
  have h10 : ∀ᶠ p : ℕ in Filter.atTop,
      3 * ((4 * c₂ / c₁) * (1 + 2 * a * (p : ℝ) / (C * Real.log (p : ℝ))) *
            Real.exp (-((1 + δ) * Real.log (p : ℝ)))) ≤ 1 / 6 := by
    have hdec : Filter.Tendsto (fun p : ℕ => Real.exp (-(δ * Real.log (p : ℝ)))) Filter.atTop (nhds 0) := by
      simpa [Real.exp_neg] using tendsto_inv_atTop_zero.comp
        (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hδ_pos hlog_inf))
    let Mconst : ℝ := 3 * (4 * c₂ / c₁) * (1 + 2 * a / C)
    have hMpos : 0 < Mconst := by positivity
    filter_upwards [hdec.eventually_le_const (div_pos (by norm_num : (0 : ℝ) < 1 / 6) hMpos), h2, h1] with p hdec_p hlog1 hp3
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hl_pos : (0 : ℝ) < Real.log (p : ℝ) := by linarith
    have hexp_split : Real.exp (-((1 + δ) * Real.log (p : ℝ))) = (p : ℝ)⁻¹ * Real.exp (-(δ * Real.log (p : ℝ))) := by
      rw [show -((1 + δ) * Real.log (p : ℝ)) = -Real.log (p : ℝ) + -(δ * Real.log (p : ℝ)) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log hp_pos]
    have hlin : 1 + 2 * a * (p : ℝ) / (C * Real.log (p : ℝ)) ≤ (1 + 2 * a / C) * (p : ℝ) := by
      have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      have h2 : 2 * a * (p : ℝ) / (C * Real.log (p : ℝ)) ≤ (2 * a / C) * (p : ℝ) := by
        rw [show 2 * a * (p : ℝ) / (C * Real.log (p : ℝ)) = ((2 * a / C) * (p : ℝ)) / Real.log (p : ℝ) by ring]
        exact div_le_self (by positivity) hlog1.le
      linarith
    rw [hexp_split]
    calc 3 * ((4 * c₂ / c₁) * (1 + 2 * a * (p : ℝ) / (C * Real.log (p : ℝ))) *
            ((p : ℝ)⁻¹ * Real.exp (-(δ * Real.log (p : ℝ)))))
        ≤ 3 * ((4 * c₂ / c₁) * ((1 + 2 * a / C) * (p : ℝ)) *
            ((p : ℝ)⁻¹ * Real.exp (-(δ * Real.log (p : ℝ))))) := by
          gcongr
      _ = Mconst * Real.exp (-(δ * Real.log (p : ℝ))) := by
          simp only [Mconst]; field_simp [hp_pos.ne']
      _ ≤ Mconst * ((1 / 6) / Mconst) := mul_le_mul_of_nonneg_left hdec_p hMpos.le
      _ = 1 / 6 := mul_div_cancel₀ _ hMpos.ne'
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] with p hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10
  exact ⟨hp1, hp2, hp3, hp4, hp5.1, hp5.2, hp6, hp7, hp8, hp9, hp10⟩

/-- **Theorem 3.12(3d) (Super-polynomial asymptotic `S(p) ≥ exp((π²/3 - ε) p / ln p)` from Hardy--Ramanujan).**
Explicitly parameterized by the two-sided classical Hardy--Ramanujan partition asymptotic `hHR`. -/
theorem theorem_3_12_superpoly_asymptotic
    (hHR : ∃ c₁ c₂ : ℝ, ∃ N₀ : ℕ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, N₀ ≤ n →
        c₁ / (n : ℝ) * Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt (n : ℝ)) ≤
          (Fintype.card (Nat.Partition n) : ℝ) ∧
        (Fintype.card (Nat.Partition n) : ℝ) ≤
          c₂ / (n : ℝ) * Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      Real.exp ((Real.pi ^ 2 / 3 - ε) * (p : ℝ) / Real.log (p : ℝ)) ≤ (boxLowerBound p : ℝ) := by
  obtain ⟨c₁, c₂, N₀, hc₁, hc₂, hHR⟩ := hHR
  intro ε hε
  let C : ℝ := Real.pi * Real.sqrt (2 / 3)
  have hC_pos : 0 < C := mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
  have hC_sq : C ^ 2 = 2 * Real.pi ^ 2 / 3 := by
    simp only [C, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]; ring
  let δ : ℝ := min (ε / (4 * (Real.pi ^ 2 / 3))) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (div_pos hε (mul_pos (by norm_num) (div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)))) (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_eps : δ * (Real.pi ^ 2 / 3) ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * (Real.pi ^ 2 / 3)) := min_le_left _ _
    have hpos : 0 < Real.pi ^ 2 / 3 := div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)
    calc δ * (Real.pi ^ 2 / 3) ≤ (ε / (4 * (Real.pi ^ 2 / 3))) * (Real.pi ^ 2 / 3) :=
          mul_le_mul_of_nonneg_right h1 hpos.le
      _ = ε / 4 := by field_simp [hpos.ne']
  let a : ℝ := (1 - δ) * C / 2
  have ha_pos : 0 < a := div_pos (mul_pos (by linarith) hC_pos) (by norm_num)
  let B₀ : ℝ := ∑ j ∈ Finset.range (max N₀ 2), (Fintype.card (Nat.Partition j) : ℝ)
  have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let Dof := superpolyDof a
  have hgeom_sum := geom_sum_exp_sqrt hC_pos
  have hev_p := superpoly_eventually_bounds c₁ c₂ C δ a B₀ ε N₀ hc₁ hc₂ hC_pos hδ_pos ha_pos hB₀_nn hε
  rw [Filter.eventually_atTop] at hev_p
  obtain ⟨P₀, hP₀⟩ := hev_p
  refine ⟨P₀, fun p hp => ?_⟩
  obtain ⟨hp3, hlog1, ha_le, h2_le, hD_big, h2p_le, hD_box, hlog_bd, hb1, hb2, hb3⟩ := hP₀ p hp
  have hp1 : 1 ≤ p := by omega
  have hD_le_nat : Dof p ≤ p * (p + 1) := by exact_mod_cast hD_box
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < Real.log (p : ℝ) := by linarith
  have hD_pos : (0 : ℝ) < (Dof p : ℝ) := by linarith
  have hD_ge_N0 : N₀ ≤ Dof p := by
    have : (N₀ : ℝ) ≤ (Dof p : ℝ) := le_trans (le_trans (by exact_mod_cast le_max_left N₀ 2) (by linarith : (max N₀ 2 : ℝ) ≤ (max N₀ 2 : ℝ) + (p : ℝ) + 2)) hD_big
    exact_mod_cast this
  -- Apply `boxLowerBound_ge_partition_minus_tail` and cast to `ℝ`!
  have hS_int := boxLowerBound_ge_partition_minus_tail (D := Dof p) hp1 hD_le_nat
  have hS_real : (Fintype.card (Nat.Partition (Dof p)) : ℝ) -
      3 * ∑ j ∈ Finset.range (Dof p - p), (Fintype.card (Nat.Partition j) : ℝ) ≤ (boxLowerBound p : ℝ) := by
    have hcast := (Int.cast_le (R := ℝ)).mpr hS_int
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_natCast] using hcast
  -- Lower bound `p(Dof p)` by `L_D := (c₁ / D) * exp(C √D)`!
  let L_D : ℝ := c₁ / (Dof p : ℝ) * Real.exp (C * Real.sqrt (Dof p : ℝ))
  have hLD_pos : 0 < L_D := by positivity
  have hpD_ge : L_D ≤ (Fintype.card (Nat.Partition (Dof p)) : ℝ) := (hHR (Dof p) hD_ge_N0).1
  -- Split `∑_{j < D - p} p(j)` into three parts: `j < max N₀ 2`, `max N₀ 2 ≤ j ≤ M / 2`, and `M / 2 < j ≤ M` (`M := D - p`)!
  let M : ℕ := Dof p - p
  have hM_ge2 : max N₀ 2 ≤ M := by
    have h1 : (max N₀ 2 : ℝ) + (p : ℝ) ≤ (Dof p : ℝ) := by linarith
    have h2 : max N₀ 2 + p ≤ Dof p := by exact_mod_cast h1
    omega
  have hM_ge_half : (Dof p : ℝ) / 2 ≤ (M : ℝ) := by
    have hp_le_D : p ≤ Dof p := by exact_mod_cast (by linarith : (p : ℝ) ≤ (Dof p : ℝ))
    have hM_cast : (M : ℝ) = (Dof p : ℝ) - (p : ℝ) := Nat.cast_sub hp_le_D
    linarith
  have htail_split : ∑ j ∈ Finset.range M, (Fintype.card (Nat.Partition j) : ℝ) ≤
      B₀ + c₂ * (Dof p : ℝ) * Real.exp (C * Real.sqrt ((Dof p : ℝ) / 2)) +
      (4 * c₂ / (Dof p : ℝ)) * (1 + 2 * Real.sqrt (M : ℝ) / C) * Real.exp (C * Real.sqrt (M : ℝ)) := by
    have hsub1 : Finset.range M ⊆ Finset.range (max N₀ 2) ∪
        ((Finset.range M).filter fun j => max N₀ 2 ≤ j ∧ j ≤ M / 2) ∪
        ((Finset.range M).filter fun j => max N₀ 2 ≤ j ∧ M / 2 < j) := by
      intro j hj
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter] at hj ⊢
      by_cases h1 : j < max N₀ 2
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : j ≤ M / 2
        · exact Or.inl (Or.inr ⟨hj, by omega, h2⟩)
        · exact Or.inr ⟨hj, by omega, by omega⟩
    have hle_u : ∑ j ∈ Finset.range M, (Fintype.card (Nat.Partition j) : ℝ) ≤
        B₀ + (∑ j ∈ (Finset.range M).filter (fun j => max N₀ 2 ≤ j ∧ j ≤ M / 2), (Fintype.card (Nat.Partition j) : ℝ)) +
        (∑ j ∈ (Finset.range M).filter (fun j => max N₀ 2 ≤ j ∧ M / 2 < j), (Fintype.card (Nat.Partition j) : ℝ)) := by
      calc ∑ j ∈ Finset.range M, (Fintype.card (Nat.Partition j) : ℝ)
          ≤ ∑ j ∈ Finset.range (max N₀ 2) ∪
              ((Finset.range M).filter fun j => max N₀ 2 ≤ j ∧ j ≤ M / 2) ∪
              ((Finset.range M).filter fun j => max N₀ 2 ≤ j ∧ M / 2 < j), (Fintype.card (Nat.Partition j) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => Nat.cast_nonneg _
        _ ≤ _ := by
            have hsum_un : ∀ (s₁ s₂ : Finset ℕ),
                ∑ j ∈ s₁ ∪ s₂, (Fintype.card (Nat.Partition j) : ℝ) ≤
                  (∑ j ∈ s₁, (Fintype.card (Nat.Partition j) : ℝ)) + ∑ j ∈ s₂, (Fintype.card (Nat.Partition j) : ℝ) := fun s₁ s₂ => by
              have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun j => (Fintype.card (Nat.Partition j) : ℝ))
              have hnn : 0 ≤ ∑ j ∈ s₁ ∩ s₂, (Fintype.card (Nat.Partition j) : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
              linarith
            have h1 := hsum_un (Finset.range (max N₀ 2) ∪ ((Finset.range M).filter fun j => max N₀ 2 ≤ j ∧ j ≤ M / 2))
              ((Finset.range M).filter fun j => max N₀ 2 ≤ j ∧ M / 2 < j)
            have h2 := hsum_un (Finset.range (max N₀ 2))
              ((Finset.range M).filter fun j => max N₀ 2 ≤ j ∧ j ≤ M / 2)
            linarith
    -- Bound part 2 (`max N₀ 2 ≤ j ≤ M / 2`):
    have hpart2 : ∑ j ∈ (Finset.range M).filter (fun j => max N₀ 2 ≤ j ∧ j ≤ M / 2), (Fintype.card (Nat.Partition j) : ℝ) ≤
        c₂ * (Dof p : ℝ) * Real.exp (C * Real.sqrt ((Dof p : ℝ) / 2)) := by
      have hterm : ∀ j ∈ (Finset.range M).filter (fun j => max N₀ 2 ≤ j ∧ j ≤ M / 2),
          (Fintype.card (Nat.Partition j) : ℝ) ≤ c₂ * Real.exp (C * Real.sqrt ((Dof p : ℝ) / 2)) := fun j hj => by
        have ⟨_, hgeN, hleH⟩ := Finset.mem_filter.mp hj
        have hjN0 : N₀ ≤ j := le_trans (le_max_left N₀ 2) hgeN
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_trans (by omega : 1 ≤ max N₀ 2) hgeN)
        have hj_half : (j : ℝ) ≤ (Dof p : ℝ) / 2 := by
          have : 2 * j ≤ Dof p := by omega
          have : (2 : ℝ) * (j : ℝ) ≤ (Dof p : ℝ) := by exact_mod_cast this
          linarith
        calc (Fintype.card (Nat.Partition j) : ℝ)
            ≤ c₂ / (j : ℝ) * Real.exp (C * Real.sqrt (j : ℝ)) := (hHR j hjN0).2
          _ ≤ c₂ * Real.exp (C * Real.sqrt (j : ℝ)) :=
              mul_le_mul_of_nonneg_right (div_le_self hc₂.le hj1) (Real.exp_pos _).le
          _ ≤ c₂ * Real.exp (C * Real.sqrt ((Dof p : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hj_half) hC_pos.le)) hc₂.le
      calc _ ≤ ∑ _j ∈ (Finset.range M).filter (fun j => max N₀ 2 ≤ j ∧ j ≤ M / 2),
              (c₂ * Real.exp (C * Real.sqrt ((Dof p : ℝ) / 2))) := Finset.sum_le_sum hterm
        _ = (((Finset.range M).filter (fun j => max N₀ 2 ≤ j ∧ j ≤ M / 2)).card : ℝ) *
              (c₂ * Real.exp (C * Real.sqrt ((Dof p : ℝ) / 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Dof p : ℝ) * (c₂ * Real.exp (C * Real.sqrt ((Dof p : ℝ) / 2))) := by
            have hcle : ((Finset.range M).filter (fun j => max N₀ 2 ≤ j ∧ j ≤ M / 2)).card ≤ Dof p :=
              (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; omega)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcle) (by positivity)
        _ = _ := by ring
    -- Bound part 3 (`M / 2 < j < M`): `j ≥ M / 2 ≥ D / 4`, so `c₂ / j ≤ 4 c₂ / D`!
    have hpart3 : ∑ j ∈ (Finset.range M).filter (fun j => max N₀ 2 ≤ j ∧ M / 2 < j), (Fintype.card (Nat.Partition j) : ℝ) ≤
        (4 * c₂ / (Dof p : ℝ)) * (1 + 2 * Real.sqrt (M : ℝ) / C) * Real.exp (C * Real.sqrt (M : ℝ)) := by
      have hterm : ∀ j ∈ (Finset.range M).filter (fun j => max N₀ 2 ≤ j ∧ M / 2 < j),
          (Fintype.card (Nat.Partition j) : ℝ) ≤ (4 * c₂ / (Dof p : ℝ)) * Real.exp (C * Real.sqrt (j : ℝ)) := fun j hj => by
        have ⟨_, hgeN, hgtH⟩ := Finset.mem_filter.mp hj
        have hjN0 : N₀ ≤ j := le_trans (le_max_left N₀ 2) hgeN
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
        have h4j : (Dof p : ℝ) ≤ 4 * (j : ℝ) := by
          have h1 : M ≤ 2 * j := by omega
          have h2 : (M : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast h1
          linarith
        have hc2_le : c₂ / (j : ℝ) ≤ 4 * c₂ / (Dof p : ℝ) := by
          rw [div_le_div_iff₀ hj_pos hD_pos]; nlinarith [hc₂]
        exact (hHR j hjN0).2.trans (mul_le_mul_of_nonneg_right hc2_le (Real.exp_pos _).le)
      calc _ ≤ ∑ j ∈ (Finset.range M).filter (fun j => max N₀ 2 ≤ j ∧ M / 2 < j),
              ((4 * c₂ / (Dof p : ℝ)) * Real.exp (C * Real.sqrt (j : ℝ))) := Finset.sum_le_sum hterm
        _ = (4 * c₂ / (Dof p : ℝ)) * ∑ j ∈ (Finset.range M).filter (fun j => max N₀ 2 ≤ j ∧ M / 2 < j),
              Real.exp (C * Real.sqrt (j : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ (4 * c₂ / (Dof p : ℝ)) * ∑ j ∈ Finset.range (M + 1), Real.exp (C * Real.sqrt (j : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (Real.exp_pos _).le) (by positivity)
            intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega)
        _ ≤ (4 * c₂ / (Dof p : ℝ)) * ((1 + 2 * Real.sqrt (M : ℝ) / C) * Real.exp (C * Real.sqrt (M : ℝ))) :=
            mul_le_mul_of_nonneg_left (hgeom_sum M (by omega)) (by positivity)
        _ = _ := by ring
    linarith only [hle_u, hpart2, hpart3]
  -- Show the third piece satisfies `3 * part3 ≤ (1 / 6) * L_D` using `C * (√D - √M) ≥ (1 + δ) * log p`!
  have hsqrtD_le : Real.sqrt (Dof p : ℝ) ≤ a * (p : ℝ) / Real.log (p : ℝ) := by
    have hfl : (Dof p : ℝ) ≤ (a * (p : ℝ) / Real.log (p : ℝ)) ^ 2 := by
      rw [show (a * (p : ℝ) / Real.log (p : ℝ)) ^ 2 = a ^ 2 * (p : ℝ) ^ 2 / (Real.log (p : ℝ)) ^ 2 by ring]
      exact Nat.floor_le (by positivity)
    exact (Real.sqrt_le_sqrt hfl).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrtM_le : Real.sqrt (M : ℝ) ≤ a * (p : ℝ) / Real.log (p : ℝ) :=
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le (Dof p) p))).trans hsqrtD_le
  have hgap_DM : (1 + δ) * Real.log (p : ℝ) ≤ C * Real.sqrt (Dof p : ℝ) - C * Real.sqrt (M : ℝ) := by
    have hp_le_D : p ≤ Dof p := Nat.cast_le.mp (by linarith only [h2p_le, hp_pos] : (p : ℝ) ≤ (Dof p : ℝ))
    have hsq_diff : Real.sqrt (Dof p : ℝ) ^ 2 - Real.sqrt (M : ℝ) ^ 2 = (p : ℝ) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub hp_le_D]; ring
    have hsqM_le_D : Real.sqrt (M : ℝ) ≤ Real.sqrt (Dof p : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le (Dof p) p))
    have hgap1 : (p : ℝ) / (2 * Real.sqrt (Dof p : ℝ)) ≤ Real.sqrt (Dof p : ℝ) - Real.sqrt (M : ℝ) := by
      rw [div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hD_pos))]
      calc (p : ℝ) = (Real.sqrt (Dof p : ℝ) - Real.sqrt (M : ℝ)) * (Real.sqrt (Dof p : ℝ) + Real.sqrt (M : ℝ)) := by
            rw [← hsq_diff]; ring
        _ ≤ (Real.sqrt (Dof p : ℝ) - Real.sqrt (M : ℝ)) * (2 * Real.sqrt (Dof p : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hsqM_le_D]) (sub_nonneg.mpr hsqM_le_D)
    have hgap2 : C / (2 * a) * Real.log (p : ℝ) ≤ C * ((p : ℝ) / (2 * Real.sqrt (Dof p : ℝ))) := by
      have h1 : Real.log (p : ℝ) / (2 * a) ≤ (p : ℝ) / (2 * Real.sqrt (Dof p : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hD_pos))]
        have hmul := mul_le_mul_of_nonneg_left hsqrtD_le hl_pos.le
        have : Real.log (p : ℝ) * (a * (p : ℝ) / Real.log (p : ℝ)) = a * (p : ℝ) := by field_simp [hl_pos.ne']
        linarith only [hmul, this]
      calc C / (2 * a) * Real.log (p : ℝ) = C * (Real.log (p : ℝ) / (2 * a)) := by ring
        _ ≤ C * ((p : ℝ) / (2 * Real.sqrt (Dof p : ℝ))) := mul_le_mul_of_nonneg_left h1 hC_pos.le
    have hC2a : 1 + δ ≤ C / (2 * a) := by
      have h1 : C / (2 * a) = 1 / (1 - δ) := by simp only [a]; field_simp [hC_pos.ne', show (1 - δ) ≠ 0 by linarith only [hδ_le]]
      rw [h1, le_div_iff₀ (by linarith only [hδ_le] : 0 < 1 - δ)]
      linarith only [sq_nonneg δ, show (1 + δ) * (1 - δ) = 1 - δ ^ 2 by ring]
    calc (1 + δ) * Real.log (p : ℝ) ≤ (C / (2 * a)) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hC2a hl_pos.le
      _ ≤ C * ((p : ℝ) / (2 * Real.sqrt (Dof p : ℝ))) := hgap2
      _ ≤ C * (Real.sqrt (Dof p : ℝ) - Real.sqrt (M : ℝ)) := mul_le_mul_of_nonneg_left hgap1 hC_pos.le
      _ = C * Real.sqrt (Dof p : ℝ) - C * Real.sqrt (M : ℝ) := by ring
  have hpart3_ratio : 3 * ((4 * c₂ / (Dof p : ℝ)) * (1 + 2 * Real.sqrt (M : ℝ) / C) * Real.exp (C * Real.sqrt (M : ℝ))) ≤ (1 / 6) * L_D := by
    have hfac : 3 * ((4 * c₂ / (Dof p : ℝ)) * (1 + 2 * Real.sqrt (M : ℝ) / C) * Real.exp (C * Real.sqrt (M : ℝ))) =
        (3 * ((4 * c₂ / c₁) * (1 + 2 * Real.sqrt (M : ℝ) / C) * Real.exp (-(C * Real.sqrt (Dof p : ℝ) - C * Real.sqrt (M : ℝ))))) * L_D := by
      simp only [L_D, Real.exp_neg, Real.exp_sub]
      field_simp [hc₁.ne', hD_pos.ne', (Real.exp_pos _).ne']
    rw [hfac]
    refine mul_le_mul_of_nonneg_right ?_ hLD_pos.le
    calc 3 * ((4 * c₂ / c₁) * (1 + 2 * Real.sqrt (M : ℝ) / C) * Real.exp (-(C * Real.sqrt (Dof p : ℝ) - C * Real.sqrt (M : ℝ))))
        ≤ 3 * ((4 * c₂ / c₁) * (1 + 2 * a * (p : ℝ) / (C * Real.log (p : ℝ))) * Real.exp (-((1 + δ) * Real.log (p : ℝ)))) := by
          have h1 : 1 + 2 * Real.sqrt (M : ℝ) / C ≤ 1 + 2 * a * (p : ℝ) / (C * Real.log (p : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hsqrtM_le (show 0 ≤ 2 / C by positivity)
            linarith only [this, show 2 / C * Real.sqrt (M : ℝ) = 2 * Real.sqrt (M : ℝ) / C by ring,
                      show 2 / C * (a * (p : ℝ) / Real.log (p : ℝ)) = 2 * a * (p : ℝ) / (C * Real.log (p : ℝ)) by ring]
          have h2 : Real.exp (-(C * Real.sqrt (Dof p : ℝ) - C * Real.sqrt (M : ℝ))) ≤
              Real.exp (-((1 + δ) * Real.log (p : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hgap_DM)
          gcongr
      _ ≤ 1 / 6 := hb3
  have hpart1_ratio : 3 * B₀ ≤ (1 / 6) * L_D := by
    have := (div_le_iff₀ hLD_pos).mp (by linarith only [hb1] : B₀ / L_D ≤ 1 / 18)
    linarith only [this]
  have hpart2_ratio : 3 * (c₂ * (Dof p : ℝ) * Real.exp (C * Real.sqrt ((Dof p : ℝ) / 2))) ≤ (1 / 6) * L_D := by
    have := (div_le_iff₀ hLD_pos).mp (by linarith only [hb2] : c₂ * (Dof p : ℝ) * Real.exp (C * Real.sqrt ((Dof p : ℝ) / 2)) / L_D ≤ 1 / 18)
    linarith only [this]
  have hS_ge_half : (1 / 2) * L_D ≤ (boxLowerBound p : ℝ) := by
    linarith only [hS_real, hpD_ge, htail_split, hpart1_ratio, hpart2_ratio, hpart3_ratio]
  -- Finally, show `exp((π²/3 - ε) * p / log p) ≤ (1 / 2) * L_D = exp(C * √D - log(2 D / c₁))`!
  have hsqrtD_ge : a * (p : ℝ) / Real.log (p : ℝ) - 1 ≤ Real.sqrt (Dof p : ℝ) := by
    have hfl := Nat.lt_floor_add_one (a ^ 2 * (p : ℝ) ^ 2 / (Real.log (p : ℝ)) ^ 2)
    have hsq : (a * (p : ℝ) / Real.log (p : ℝ) - 1) ^ 2 ≤ (Dof p : ℝ) := by
      have h1 : (a * (p : ℝ) / Real.log (p : ℝ)) ^ 2 = a ^ 2 * (p : ℝ) ^ 2 / (Real.log (p : ℝ)) ^ 2 := by ring
      have h2 : (a * (p : ℝ) / Real.log (p : ℝ) - 1) ^ 2 ≤ (a * (p : ℝ) / Real.log (p : ℝ)) ^ 2 - 1 := by
        linarith only [h2_le, show (a * (p : ℝ) / Real.log (p : ℝ) - 1) ^ 2 =
          (a * (p : ℝ) / Real.log (p : ℝ)) ^ 2 - 2 * (a * (p : ℝ) / Real.log (p : ℝ)) + 1 by ring]
      dsimp only [Dof, superpolyDof]
      linarith only [hfl, h1, h2]
    calc a * (p : ℝ) / Real.log (p : ℝ) - 1
        = Real.sqrt ((a * (p : ℝ) / Real.log (p : ℝ) - 1) ^ 2) := (Real.sqrt_sq (by linarith only [h2_le])).symm
      _ ≤ Real.sqrt (Dof p : ℝ) := Real.sqrt_le_sqrt hsq
  have haC : a * C = (1 - δ) * (Real.pi ^ 2 / 3) := by
    simp only [a]; rw [show (1 - δ) * C / 2 * C = (1 - δ) * (C ^ 2 / 2) by ring, hC_sq]; ring
  have hexp_ge : (Real.pi ^ 2 / 3 - ε) * (p : ℝ) / Real.log (p : ℝ) ≤
      C * Real.sqrt (Dof p : ℝ) - Real.log (2 * (Dof p : ℝ) / c₁) := by
    have h1 : (1 - δ) * (Real.pi ^ 2 / 3) * ((p : ℝ) / Real.log (p : ℝ)) - C ≤ C * Real.sqrt (Dof p : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsqrtD_ge hC_pos.le
      rw [mul_sub, mul_one, show C * (a * (p : ℝ) / Real.log (p : ℝ)) = (a * C) * ((p : ℝ) / Real.log (p : ℝ)) by ring, haC] at hmul
      exact hmul
    have hpl_nn : 0 ≤ (p : ℝ) / Real.log (p : ℝ) := (div_pos hp_pos hl_pos).le
    have h2 : (Real.pi ^ 2 / 3 - ε) * ((p : ℝ) / Real.log (p : ℝ)) ≤
        (1 - δ) * (Real.pi ^ 2 / 3) * ((p : ℝ) / Real.log (p : ℝ)) - (ε / 4) * ((p : ℝ) / Real.log (p : ℝ)) := by
      have hcoef : Real.pi ^ 2 / 3 - ε ≤ (1 - δ) * (Real.pi ^ 2 / 3) - ε / 4 := by linarith only [hδ_eps, hε]
      have hmul := mul_le_mul_of_nonneg_right hcoef hpl_nn
      linarith only [hmul, show ((1 - δ) * (Real.pi ^ 2 / 3) - ε / 4) * ((p : ℝ) / Real.log (p : ℝ)) =
        (1 - δ) * (Real.pi ^ 2 / 3) * ((p : ℝ) / Real.log (p : ℝ)) - (ε / 4) * ((p : ℝ) / Real.log (p : ℝ)) by ring]
    rw [show (Real.pi ^ 2 / 3 - ε) * (p : ℝ) / Real.log (p : ℝ) = (Real.pi ^ 2 / 3 - ε) * ((p : ℝ) / Real.log (p : ℝ)) by ring]
    linarith only [h1, h2, hlog_bd]
  have hhalf_eq : (1 / 2) * L_D = Real.exp (C * Real.sqrt (Dof p : ℝ) - Real.log (2 * (Dof p : ℝ) / c₁)) := by
    rw [Real.exp_sub, Real.exp_log (by positivity)]
    simp only [L_D]; field_simp [hc₁.ne', hD_pos.ne']
  exact (Real.exp_le_exp.mpr hexp_ge).trans (hhalf_eq ▸ hS_ge_half)

end

end FlatteningBarriers
