import FlatteningBarriers.LovitzLemmas
import FlatteningBarriers.MainTheorems
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Higher-Jet Hermite--Vandermonde Blocks and Complementary 1-Jet Duality

This module formalizes Subsection 3.1 of *Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors* (version 2, `flattening_barriers.tex`)
unconditionally from Mathlib v4.28.0 and the existing v1 `FlatteningBarriers`
library (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms):

- `jetTensor` & `jetTensor_eq_lovitzS`: the `r`-jet truncated Hermite--Vandermonde tensor `T_{q, b}^α`,
  agreeing identically with `lovitzS p` at `r = 1, b = ![p+1, p], α a = a.1`;
- `theorem_3_3_part1`: upper block cap `b_j ≤ p + 1` (kernel lower bound);
- `theorem_3_3_part2_subspace` & `theorem_3_3_part2_flag`: necessity of
  `b_0 = p + 1` (explicit `C(q - b_0, p - b_0)` kernel subspace and general
  `h(D)` Vandermonde flag-filtration bound);
- `theorem_3_3_part3_leibniz`, `theorem_3_3_part3_factor`,
  `theorem_3_3_part3_shift`, `theorem_3_3_part3_det_shift`,
  `theorem_3_3_part3_ker_shift`: nodal factorization,
  Leibniz derivative formula, and node-translation invariance of `det 𝒦_p` and `dim ker 𝒦_p`;
- `theorem_3_3_part4`: Cauchy-residue cokernel representation (`1 ≤ b_j ≤ p + 1`);
- `theorem_3_4_one_jet_duality`: complementary `1`-jet duality between
  `T_{q, (p+1, b_1)}^α` and `T_{q, (p+1, p+1-b_1)}^α`;
- `lovitzSq1`, `lovitzSq1_inj`, `lovitzSq1_rank`, `corollary_3_5_part1_brk`,
  `koszul_three_gen_semigroup_full_rank`, `theorem_1_1_part2_v2`,
  `semigroup3_iff_intervals`, `corollary_3_5_part2`, `corollary_3_5_small_odd`,
  `corollary_3_5_part3`, `corollary_3_5_q13_reduction`: all-odd-`q` invertibility of
  `S_{q, 1}`, exact Frobenius number `F(p+1, p+2, 2p+1)`, `p - 3` gap set,
  unconditional closure of `q ∈ {3, 5, 7}`, and `q = 13` reduction;
- `koszul_invertible_implies_concise`, `semigroup_q9_ge_9`,
  `semigroup_q11_ge_11`, `proposition_3_6_from_certs`: structural wrappers for
  Proposition 3.6 taking the three finite matrix-rank certificates as explicit
  hypotheses.
-/

open scoped BigOperators Matrix Polynomial
open Finset

namespace FlatteningBarriers

noncomputable section

/-! ## Section 1: Basic Koszul, Sign, and Polynomial Helpers -/

private lemma card_subFin' (n k : ℕ) : Fintype.card (SubFin n k) = Nat.choose n k := by
  have heq : SubFin n k ≃ Finset.powersetCard k (univ : Finset (Fin n)) :=
    { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma choose_central_eq' (p : ℕ) :
    Nat.choose (2 * p + 1) (p + 1) = Nat.choose (2 * p + 1) p := by
  rw [← Nat.choose_symm (by omega : p ≤ 2 * p + 1)]
  congr 1; omega

def kSign {n : ℕ} (S : Finset (Fin n)) (a : Fin n) : ℂ :=
  (-1 : ℂ) ^ (S.filter fun x => x < a).card

lemma kSign_erase {n : ℕ} (J : Finset (Fin n)) (a : Fin n) :
    kSign (J.erase a) a = kSign J a := by
  simp only [kSign]
  congr 2; ext x
  simp only [mem_filter, mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ => ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ => ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩⟩

lemma kSign_insert {n : ℕ} (I : Finset (Fin n)) (a : Fin n) :
    kSign (insert a I) a = kSign I a := by
  simp only [kSign]
  congr 2; ext x
  simp only [mem_filter, mem_insert]
  exact ⟨fun ⟨h, hlt⟩ => ⟨h.resolve_left (ne_of_lt hlt), hlt⟩, fun ⟨hx, hlt⟩ => ⟨Or.inr hx, hlt⟩⟩

lemma kSign_orderEmb {n m : ℕ} (J : Finset (Fin n)) (hJ : J.card = m) (r : Fin m) :
    kSign J (J.orderEmbOfFin hJ r) = (-1 : ℂ) ^ r.1 := by
  simp only [kSign]
  congr 2
  have himg : J.filter (fun x => x < J.orderEmbOfFin hJ r) =
      (Finset.univ.filter fun s : Fin m => s < r).image (J.orderEmbOfFin hJ) := by
    ext x; simp only [mem_filter, mem_image, mem_univ, true_and]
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
    ext s; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_range]
    exact ⟨fun hs => ⟨s.1, hs, Fin.ext rfl⟩, fun ⟨t, ht, hst⟩ => hst ▸ ht⟩
  rw [hfin, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

private lemma koszulFlat_mulVec_apply' {nA nB nC p : ℕ} (T : Tensor3 nA nB nC)
    (w : SubFin nA p × Fin nB → ℂ) (J : SubFin nA (p + 1)) (c : Fin nC) :
    (koszulFlat p T).mulVec w (J, c) =
      ∑ a : {x : Fin nA // x ∈ J.1},
        kSign J.1 a.1 *
          ∑ b : Fin nB, T a.1 b c *
            w (⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩, b) := by
  classical
  simp only [Matrix.mulVec, dotProduct, koszulFlat]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  conv_lhs => arg 2; ext I; rw [Finset.sum_comm]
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
  · have hcond : a ∉ Ia.1 ∧ insert a Ia.1 = J.1 := ⟨notMem_erase a J.1, insert_erase ha⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [if_pos hcond]
    have hs : (-1 : ℂ) ^ (Ia.1.filter fun x => x < a).card = kSign J.1 a := kSign_erase J.1 a
    rw [hs]; ring
  · intro I _ hne
    refine Finset.sum_eq_zero fun b _ => ?_
    have hfail : ¬ (a ∉ I.1 ∧ insert a I.1 = J.1) := by
      rintro ⟨hnot, hins⟩
      apply hne; apply Subtype.ext
      change I.1 = J.1.erase a
      rw [← hins, erase_insert hnot]
    simp [hfail]
  · intro h; exact absurd (mem_univ Ia) h

private lemma vandermonde_col_inj' {m : ℕ} (xs : Fin m → ℂ) (hxs : Function.Injective xs)
    (u : Fin m → ℂ) (hu : ∀ k : Fin m, ∑ j : Fin m, xs j ^ k.1 * u j = 0) : u = 0 := by
  have hdet : (Matrix.vandermonde xs)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]; exact hxs
  refine Matrix.eq_zero_of_mulVec_eq_zero hdet ?_
  ext k; simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using hu k

private lemma rank_eq_card_of_mulVec_inj' {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℂ)
    (hinj : ∀ w : β → ℂ, A.mulVec w = 0 → w = 0) : A.rank = Fintype.card β := by
  have hker : LinearMap.ker (Matrix.mulVecLin A) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun w hw => hinj w hw
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A)
  rw [hker, finrank_bot, add_zero, Module.finrank_pi] at hrn
  exact hrn

private lemma deriv_iter_add (t : ℕ) (P Q : ℂ[X]) :
    Polynomial.derivative^[t] (P + Q) = Polynomial.derivative^[t] P + Polynomial.derivative^[t] Q := by
  induction t with | zero => simp | succ t ih => simp [Function.iterate_succ_apply', ih, map_add]

private lemma deriv_iter_sub (t : ℕ) (P Q : ℂ[X]) :
    Polynomial.derivative^[t] (P - Q) = Polynomial.derivative^[t] P - Polynomial.derivative^[t] Q := by
  induction t with | zero => simp | succ t ih => simp [Function.iterate_succ_apply', ih, map_sub]

private lemma deriv_iter_sum {ι : Type*} (s : Finset ι) (t : ℕ) (f : ι → ℂ[X]) :
    Polynomial.derivative^[t] (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.derivative^[t] (f i) := by
  induction t with | zero => simp | succ t ih => simp [Function.iterate_succ_apply', ih, map_sum]

private lemma deriv_iter_C_mul (t : ℕ) (c : ℂ) (P : ℂ[X]) :
    Polynomial.derivative^[t] (Polynomial.C c * P) = Polynomial.C c * Polynomial.derivative^[t] P := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul, Function.iterate_succ_apply']

private lemma deriv_iter_smul (t : ℕ) (c : ℂ) (P : ℂ[X]) :
    Polynomial.derivative^[t] (c • P) = c • Polynomial.derivative^[t] P := by
  simp only [Polynomial.smul_eq_C_mul]; exact deriv_iter_C_mul t c P

private lemma deriv_iter_zero (t : ℕ) : Polynomial.derivative^[t] (0 : ℂ[X]) = 0 := by
  induction t with | zero => simp | succ t ih => simp [Function.iterate_succ_apply', ih]

private lemma contDiff_poly_eval (P : ℂ[X]) : ContDiff ℂ ⊤ (fun t : ℂ => P.eval t) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a => simpa only [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

private lemma iteratedDeriv_const_zero_fun (k : ℕ) (a : ℂ) :
    iteratedDeriv k (fun _ : ℂ => (0 : ℂ)) a = 0 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, show iteratedDeriv k (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 from funext ih, deriv_const]

/-- Nodal polynomial `ω_S(t) = ∏_{c ∈ S} (t - α_c)`. -/
def omegaPoly {q : ℕ} (α : Fin q → ℂ) (S : Finset (Fin q)) : ℂ[X] :=
  ∏ c ∈ S, (Polynomial.X - Polynomial.C (α c))

lemma omegaPoly_monic {q : ℕ} (α : Fin q → ℂ) (S : Finset (Fin q)) :
    (omegaPoly α S).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C (α c)

lemma omegaPoly_natDegree {q : ℕ} (α : Fin q → ℂ) (S : Finset (Fin q)) :
    (omegaPoly α S).natDegree = S.card := by
  rw [omegaPoly, Polynomial.natDegree_prod _ _ (fun c _ => Polynomial.X_sub_C_ne_zero (α c))]
  simp

lemma omegaPoly_eval {q : ℕ} (α : Fin q → ℂ) (S : Finset (Fin q)) (x : ℂ) :
    (omegaPoly α S).eval x = ∏ c ∈ S, (x - α c) := by
  simp [omegaPoly, Polynomial.eval_prod]

lemma omegaPoly_ne_zero {q : ℕ} (α : Fin q → ℂ) (S : Finset (Fin q)) :
    omegaPoly α S ≠ 0 :=
  (omegaPoly_monic α S).ne_zero

lemma omegaPoly_dvd_iff_roots {q : ℕ} {α : Fin q → ℂ} (hα : Function.Injective α)
    (S : Finset (Fin q)) (f : ℂ[X]) :
    omegaPoly α S ∣ f ↔ ∀ c ∈ S, f.eval (α c) = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ c hc
    rw [Polynomial.eval_mul, omegaPoly_eval, Finset.prod_eq_zero hc (sub_self _), zero_mul]
  · intro h
    refine Finset.prod_dvd_of_coprime ?_ fun c hc => Polynomial.dvd_iff_isRoot.mpr (h c hc)
    intro a _ b _ hne
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (Ne.isUnit (sub_ne_zero.mpr (hα.ne hne)))

lemma omegaPoly_pow_dvd_iff {q : ℕ} {α : Fin q → ℂ} (hα : Function.Injective α)
    (S : Finset (Fin q)) (m : ℕ) (f : ℂ[X]) :
    omegaPoly α S ^ m ∣ f ↔ ∀ c ∈ S, ∀ j < m, (Polynomial.derivative^[j] f).eval (α c) = 0 := by
  have hsingle : ∀ (a : ℂ) (k : ℕ) (g : ℂ[X]),
      (Polynomial.X - Polynomial.C a) ^ k ∣ g ↔
        ∀ j < k, (Polynomial.derivative^[j] g).eval a = 0 := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      intro g
      constructor
      · rintro ⟨q, rfl⟩ j hj
        have hderiv_fac : ∀ t : ℕ, ∃ r : ℂ[X],
            Polynomial.derivative^[t] ((Polynomial.X - Polynomial.C a) ^ (k + 1) * q) =
              (Polynomial.X - Polynomial.C a) ^ (k + 1 - t) * r := by
          intro t
          induction t with
          | zero => exact ⟨q, by simp⟩
          | succ t iht =>
            rcases iht with ⟨r, hr⟩
            rw [Function.iterate_succ_apply', hr]
            by_cases hlt : t < k + 1
            · have heq : k + 1 - t = (k - t) + 1 := by omega
              rw [heq, pow_succ, mul_assoc, Polynomial.derivative_mul]
              have hsub : k + 1 - (t + 1) = k - t := by omega
              rw [hsub]
              by_cases h0 : k - t = 0
              · rw [h0, pow_zero, Polynomial.derivative_one, zero_mul, zero_add, one_mul]
                exact ⟨Polynomial.derivative ((Polynomial.X - Polynomial.C a) * r), by ring⟩
              · rw [Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one,
                  Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
                have heq2 : k - t = (k - t - 1) + 1 := by omega
                have hpow : (Polynomial.X - Polynomial.C a) ^ (k - t - 1) * (Polynomial.X - Polynomial.C a) =
                    (Polynomial.X - Polynomial.C a) ^ (k - t) := by
                  rw [← pow_succ, ← heq2]
                refine ⟨Polynomial.C ((k - t : ℕ) : ℂ) * r + r +
                  (Polynomial.X - Polynomial.C a) * Polynomial.derivative r, ?_⟩
                calc (Polynomial.C ((k - t : ℕ) : ℂ) * (Polynomial.X - Polynomial.C a) ^ (k - t - 1)) *
                        ((Polynomial.X - Polynomial.C a) * r) +
                      (Polynomial.X - Polynomial.C a) ^ (k - t) * (r + (Polynomial.X - Polynomial.C a) * Polynomial.derivative r)
                    = ((Polynomial.X - Polynomial.C a) ^ (k - t - 1) * (Polynomial.X - Polynomial.C a)) *
                        (Polynomial.C ((k - t : ℕ) : ℂ) * r) +
                      (Polynomial.X - Polynomial.C a) ^ (k - t) * (r + (Polynomial.X - Polynomial.C a) * Polynomial.derivative r) := by ring
                  _ = _ := by rw [hpow]; ring
            · have heq0 : k + 1 - t = 0 := by omega
              have heq1 : k + 1 - (t + 1) = 0 := by omega
              rw [heq0, heq1, pow_zero, one_mul]
              exact ⟨Polynomial.derivative r, by ring⟩
        rcases hderiv_fac j with ⟨r, hr⟩
        rw [hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]
      · intro h
        have h0 : g.eval a = 0 := by simpa using h 0 (by omega)
        rcases Polynomial.dvd_iff_isRoot.mpr h0 with ⟨q, rfl⟩
        have hq : (Polynomial.X - Polynomial.C a) ^ k ∣ q := by
          refine (ih q).mpr fun j hj => ?_
          have hleib : ∀ (t : ℕ) (u : ℂ[X]),
              Polynomial.derivative^[t] ((Polynomial.X - Polynomial.C a) * u) =
                (Polynomial.X - Polynomial.C a) * Polynomial.derivative^[t] u +
                  (t : ℂ) • Polynomial.derivative^[t - 1] u := by
            intro t u
            induction t with
            | zero => simp
            | succ t iht =>
              rw [Function.iterate_succ_apply', iht, map_add, Polynomial.derivative_mul,
                Polynomial.derivative_X_sub_C, one_mul]
              cases t with
              | zero => simp [add_comm]
              | succ t =>
                simp only [Nat.add_sub_cancel, Polynomial.derivative_smul,
                  Function.iterate_succ_apply']
                ext d; simp [Polynomial.coeff_smul, smul_eq_mul]; ring
          have hval := h (j + 1) (by omega)
          rw [hleib (j + 1) q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, zero_add,
            Nat.add_sub_cancel, Polynomial.eval_smul, smul_eq_mul] at hval
          have hne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact (mul_eq_zero.mp hval).resolve_left hne
        rcases hq with ⟨r, rfl⟩
        exact ⟨r, by ring⟩
  rw [omegaPoly, ← Finset.prod_pow]
  constructor
  · intro hd c hc j hj
    exact (hsingle (α c) m f).mp ((Finset.dvd_prod_of_mem _ hc).trans hd) j hj
  · intro h
    refine Finset.prod_dvd_of_coprime ?_ fun c hc => (hsingle (α c) m f).mpr (h c hc)
    intro a _ b _ hne
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (Ne.isUnit (sub_ne_zero.mpr (hα.ne hne)))).pow

private lemma leibniz_linear_factor (a : ℂ) (q : ℂ[X]) (j : ℕ) :
    Polynomial.derivative^[j] ((Polynomial.X - Polynomial.C a) * q) =
      (Polynomial.X - Polynomial.C a) * Polynomial.derivative^[j] q +
        (j : ℂ) • Polynomial.derivative^[j - 1] q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Polynomial.derivative_mul,
      Polynomial.derivative_X_sub_C, one_mul]
    cases j with
    | zero => simp [add_comm]
    | succ j =>
      simp only [Nat.add_sub_cancel, Polynomial.derivative_smul, Function.iterate_succ_apply']
      ext d; simp [Polynomial.coeff_smul, smul_eq_mul]; ring

private lemma omegaPoly_deriv_eval {q : ℕ} (α : Fin q → ℂ) (J : Finset (Fin q))
    {a : Fin q} (ha : a ∈ J) :
    (Polynomial.derivative (omegaPoly α J)).eval (α a) =
      ∏ c ∈ J.erase a, (α a - α c) := by
  have hfac : omegaPoly α J = (Polynomial.X - Polynomial.C (α a)) * omegaPoly α (J.erase a) := by
    simp only [omegaPoly]; exact (Finset.mul_prod_erase J _ ha).symm
  rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero, omegaPoly_eval]

private lemma omegaPoly_deriv_eval_ne_zero {q : ℕ} {α : Fin q → ℂ} (hα : Function.Injective α)
    (J : Finset (Fin q)) {a : Fin q} (ha : a ∈ J) :
    (Polynomial.derivative (omegaPoly α J)).eval (α a) ≠ 0 := by
  rw [omegaPoly_deriv_eval α J ha]
  exact Finset.prod_ne_zero_iff.mpr fun c hc => sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hc).symm)

private lemma poly_eq_zero_of_mem_degreeLT_roots {q m : ℕ} {α : Fin q → ℂ}
    (hα : Function.Injective α) (S : Finset (Fin q)) (hS : m ≤ S.card)
    {f : ℂ[X]} (hf : f ∈ Polynomial.degreeLT ℂ m)
    (hroots : ∀ a ∈ S, f.eval (α a) = 0) : f = 0 := by
  have hdvd : omegaPoly α S ∣ f := (omegaPoly_dvd_iff_roots hα S f).mpr hroots
  by_contra hne
  have hle := Polynomial.natDegree_le_of_dvd hdvd hne
  rw [omegaPoly_natDegree] at hle
  rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hne] at hf
  have hlt : f.natDegree < m := by exact_mod_cast hf
  omega

private lemma mem_degreeLT_of_natDegree_lt {d : ℕ} {f : ℂ[X]}
    (h : f = 0 ∨ f.natDegree < d) : f ∈ Polynomial.degreeLT ℂ d := by
  rw [Polynomial.mem_degreeLT]
  rcases h with rfl | hlt
  · simp
  · by_cases h0 : f = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0]; exact_mod_cast hlt

private def poly_to_coeff_equiv (d : ℕ) :
    (Fin d → ℂ) ≃ₗ[ℂ] Polynomial.degreeLT ℂ d :=
  { toFun := fun c => ⟨∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ i.1, by
      apply mem_degreeLT_of_natDegree_lt
      by_cases h0 : d = 0
      · subst h0; left; simp
      · right
        have hle : (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ i.1).natDegree ≤ d - 1 := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun i _ => Polynomial.natDegree_mul_le.trans ?_⟩
          rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]; omega
        omega⟩
    invFun := fun f i => f.1.coeff i.1
    map_add' := fun _ _ => Subtype.ext (by simp [map_add, add_mul, Finset.sum_add_distrib])
    map_smul' := fun _ _ => Subtype.ext (by
      simp [Finset.smul_sum, Polynomial.smul_eq_C_mul, mul_assoc])
    left_inv := fun c => by
      funext i
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; exact if_neg (fun h => hne (Fin.ext h.symm))
      · intro h; exact absurd (mem_univ i) h
    right_inv := fun f => Subtype.ext (by
      ext k
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hk : k < d
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro j _ hne; exact if_neg (fun h => hne (Fin.ext h.symm))
        · intro h; exact absurd (mem_univ _) h
      · rw [Finset.sum_eq_zero (fun j _ => if_neg (by omega))]
        symm
        exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp f.2) (by exact_mod_cast (show d ≤ k by omega)))) }

private lemma degreeLT_finrank (d : ℕ) :
    Module.finrank ℂ (Polynomial.degreeLT ℂ d) = d := by
  rw [← LinearEquiv.finrank_eq (poly_to_coeff_equiv d), Module.finrank_pi, Fintype.card_fin]

private lemma lagrange_interp_eq {q : ℕ} {α : Fin q → ℂ} (hα : Function.Injective α)
    (J : Finset (Fin q)) {H : ℂ[X]} (hH : H ∈ Polynomial.degreeLT ℂ J.card) :
    H = ∑ a ∈ J, Polynomial.C (H.eval (α a) / (Polynomial.derivative (omegaPoly α J)).eval (α a)) *
      omegaPoly α (J.erase a) := by
  let R := ∑ a ∈ J, Polynomial.C (H.eval (α a) / (Polynomial.derivative (omegaPoly α J)).eval (α a)) *
    omegaPoly α (J.erase a)
  have hR_mem : R ∈ Polynomial.degreeLT ℂ J.card := by
    refine Submodule.sum_mem _ fun a ha => ?_
    apply mem_degreeLT_of_natDegree_lt
    right
    have hle : (Polynomial.C (H.eval (α a) / (Polynomial.derivative (omegaPoly α J)).eval (α a)) *
        omegaPoly α (J.erase a)).natDegree ≤ (J.erase a).card := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add, omegaPoly_natDegree]
    rw [Finset.card_erase_of_mem ha] at hle
    have hpos : 0 < J.card := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  have hdiff : H - R ∈ Polynomial.degreeLT ℂ J.card := Submodule.sub_mem _ hH hR_mem
  have hroots : ∀ c ∈ J, (H - R).eval (α c) = 0 := by
    intro c hc
    rw [Polynomial.eval_sub, sub_eq_zero]
    simp only [R, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single c]
    · rw [omegaPoly_eval, ← omegaPoly_deriv_eval α J hc,
        div_mul_cancel₀ _ (omegaPoly_deriv_eval_ne_zero hα J hc)]
    · intro a ha hne
      rw [omegaPoly_eval, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hc⟩) (sub_self _), mul_zero]
    · intro h; exact absurd hc h
  exact sub_eq_zero.mp (poly_eq_zero_of_mem_degreeLT_roots hα J le_rfl hdiff hroots)

/-! ## Section 2: Exterior-Power Matrices, Cauchy--Binet, and `GL(A)`-Equivariance -/

/-- Action of a linear map `M` on the `A`-factor of a 3-tensor. -/
def mapA {q nB nC : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) (T : Tensor3 q nB nC) : Tensor3 q nB nC :=
  fun i j k => ∑ a : Fin q, M i a * T a j k

/-- Matrix of `⋀^k M` in the ordered subset basis `SubFin q k`. -/
def extMat {q : ℕ} (k : ℕ) (M : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (SubFin q k) (SubFin q k) ℂ :=
  fun J I => (M.submatrix (J.1.orderEmbOfFin J.2) (I.1.orderEmbOfFin I.2)).det

private lemma extMat_one {q k : ℕ} : extMat k (1 : Matrix (Fin q) (Fin q) ℂ) = 1 := by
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

/-- Cauchy--Binet identity for `extMat`: `⋀^k (M * N) = (⋀^k M) * (⋀^k N)`. -/
private lemma extMat_mul {q k : ℕ} (M N : Matrix (Fin q) (Fin q) ℂ) :
    extMat k (M * N) = extMat k M * extMat k N := by
  classical
  ext J I
  simp only [extMat, Matrix.mul_apply]
  let A : Matrix (Fin k) (Fin q) ℂ := M.submatrix (J.1.orderEmbOfFin J.2) id
  let B : Matrix (Fin q) (Fin k) ℂ := N.submatrix id (I.1.orderEmbOfFin I.2)
  have hAB : (M * N).submatrix (J.1.orderEmbOfFin J.2) (I.1.orderEmbOfFin I.2) = A * B := by
    ext r s; simp [A, B, Matrix.mul_apply]
  rw [hAB]
  -- Expand `det (A * B)` along rows using `det_apply`.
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
  -- Drop non-injective `f` and group injective `f` by image `K : SubFin q k`.
  have hdrop : ∑ f : Fin k → Fin q, (∏ r : Fin k, A r (f r)) * (B.submatrix f id).det =
      ∑ f ∈ univ.filter (Function.Injective : (Fin k → Fin q) → Prop),
        (∏ r : Fin k, A r (f r)) * (B.submatrix f id).det := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_
    have hni : ¬ Function.Injective f := by simpa using hf
    have ⟨r₁, r₂, hfeq, hne⟩ := Function.not_injective_iff.mp hni
    rw [Matrix.det_zero_of_row_eq hne (by ext s; simp [hfeq]), mul_zero]
  rw [hdrop]
  -- Bijection between injective `f : Fin k → Fin q` and `SubFin q k × Equiv.Perm (Fin k)`.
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
        rw [hdetA]
    _ = (M.submatrix (J.1.orderEmbOfFin J.2) (K.1.orderEmbOfFin K.2)).det *
          (N.submatrix (K.1.orderEmbOfFin K.2) (I.1.orderEmbOfFin I.2)).det := rfl

private lemma det_cons_col_expand {q p : ℕ} (M : Matrix (Fin q) (Fin q) ℂ)
    (J : SubFin q (p + 1)) (I : SubFin q p) (a : Fin q) :
    let cols : Fin (p + 1) → Fin q := Fin.cons a (I.1.orderEmbOfFin I.2)
    (M.submatrix (J.1.orderEmbOfFin J.2) cols).det =
      ∑ r : Fin (p + 1), (-1 : ℂ) ^ r.1 * M (J.1.orderEmbOfFin J.2 r) a *
        (M.submatrix ((J.1.erase (J.1.orderEmbOfFin J.2 r)).orderEmbOfFin
          (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 r), J.2]; omega))
          (I.1.orderEmbOfFin I.2)).det := by
  intro cols
  rw [← Matrix.det_transpose, Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsub_eq : ((M.submatrix (J.1.orderEmbOfFin J.2) cols)ᵀ.submatrix Fin.succ r.succAbove)ᵀ =
      M.submatrix ((J.1.erase (J.1.orderEmbOfFin J.2 r)).orderEmbOfFin
        (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 r), J.2]; omega))
        (I.1.orderEmbOfFin I.2) := by
    ext u v
    have hsucc : (J.1.orderEmbOfFin J.2) (r.succAbove u) =
        (J.1.erase (J.1.orderEmbOfFin J.2 r)).orderEmbOfFin
          (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 r), J.2]; omega) u := by
      let f : Fin p ↪o Fin q := (Fin.succAboveOrderEmb r).trans (J.1.orderEmbOfFin J.2)
      have hrange : Set.range f = ((J.1.erase (J.1.orderEmbOfFin J.2 r) : Finset (Fin q)) : Set (Fin q)) := by
        ext x; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_erase, f, RelEmbedding.trans_apply]
        constructor
        · rintro ⟨s, rfl⟩
          exact ⟨(J.1.orderEmbOfFin J.2).injective.ne (Fin.succAbove_ne r s),
            Finset.orderEmbOfFin_mem J.1 J.2 _⟩
        · rintro ⟨hne, hxJ⟩
          have hm : x ∈ Set.range (J.1.orderEmbOfFin J.2) := by
            rw [Finset.range_orderEmbOfFin]; exact hxJ
          obtain ⟨t, rfl⟩ := hm
          have htr : t ≠ r := fun h => hne (by rw [h])
          obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq htr
          exact ⟨s, rfl⟩
      have heq : (f : Fin p → Fin q) = ((J.1.erase (J.1.orderEmbOfFin J.2 r)).orderEmbOfFin
          (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 r), J.2]; omega) : Fin p → Fin q) :=
        Finset.orderEmbOfFin_unique
          (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 r), J.2]; omega)
          (fun s => by
            have : f s ∈ Set.range f := ⟨s, rfl⟩
            rw [hrange] at this; exact this)
          f.strictMono
      exact congrFun heq u
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, cols, Fin.cons_succ, hsucc]
  rw [← Matrix.det_transpose ((M.submatrix (J.1.orderEmbOfFin J.2) cols)ᵀ.submatrix Fin.succ r.succAbove),
    hsub_eq]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, cols, Fin.cons_zero]

private lemma det_cons_col_of_not_mem {q p : ℕ} (M : Matrix (Fin q) (Fin q) ℂ)
    (J : SubFin q (p + 1)) (I : SubFin q p) {a : Fin q} (ha : a ∉ I.1) :
    let cols : Fin (p + 1) → Fin q := Fin.cons a (I.1.orderEmbOfFin I.2)
    (M.submatrix (J.1.orderEmbOfFin J.2) cols).det =
      kSign I.1 a * (M.submatrix (J.1.orderEmbOfFin J.2)
        ((insert a I.1).orderEmbOfFin (by rw [Finset.card_insert_of_notMem ha, I.2]))).det := by
  intro cols
  let J' : SubFin q (p + 1) := ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩
  have hmem : a ∈ Set.range (J'.1.orderEmbOfFin J'.2) := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self a I.1
  obtain ⟨r₀, hr₀⟩ := hmem
  have hrel : ∀ s : Fin p, J'.1.orderEmbOfFin J'.2 (r₀.succAbove s) = I.1.orderEmbOfFin I.2 s := by
    let f : Fin p ↪o Fin q := (Fin.succAboveOrderEmb r₀).trans (J'.1.orderEmbOfFin J'.2)
    have hrange : ∀ s, f s ∈ I.1 := fun s => by
      have h1 : f s ∈ insert a I.1 := Finset.orderEmbOfFin_mem J'.1 J'.2 _
      have hne : f s ≠ a := by
        intro heq; rw [← hr₀] at heq
        exact Fin.succAbove_ne r₀ s ((J'.1.orderEmbOfFin J'.2).injective heq)
      exact (Finset.mem_insert.mp h1).resolve_left hne
    have heq : (f : Fin p → Fin q) = (I.1.orderEmbOfFin I.2 : Fin p → Fin q) :=
      Finset.orderEmbOfFin_unique I.2 hrange f.strictMono
    exact fun s => congrFun heq s
  -- Build permutation `σ : Equiv.Perm (Fin (p + 1))` mapping `0 ↦ r₀` and `s.succ ↦ r₀.succAbove s`.
  let σ : Equiv.Perm (Fin (p + 1)) :=
    Equiv.ofBijective (Fin.cons r₀ r₀.succAbove) (by
      refine Finite.injective_iff_bijective.mp fun u v h => ?_
      cases u using Fin.cases with
      | zero =>
        cases v using Fin.cases with
        | zero => rfl
        | succ t => simp only [Fin.cons_zero, Fin.cons_succ] at h; exact absurd h.symm (Fin.succAbove_ne r₀ t)
      | succ s =>
        cases v using Fin.cases with
        | zero => simp only [Fin.cons_zero, Fin.cons_succ] at h; exact absurd h (Fin.succAbove_ne r₀ s)
        | succ t =>
          simp only [Fin.cons_succ] at h
          exact congrArg Fin.succ (Fin.succAbove_right_injective h))
  have hcols : cols = (J'.1.orderEmbOfFin J'.2) ∘ σ := by
    funext u
    cases u using Fin.cases with
    | zero => simp [cols, σ, hr₀]
    | succ s => simp [cols, σ, hrel s]
  have hsub : M.submatrix (J.1.orderEmbOfFin J.2) cols =
      (M.submatrix (J.1.orderEmbOfFin J.2) (J'.1.orderEmbOfFin J'.2)).submatrix id σ := by
    ext u v; simp [hcols]
  rw [hsub, ← Matrix.det_transpose, show ((M.submatrix (J.1.orderEmbOfFin J.2) (J'.1.orderEmbOfFin J'.2)).submatrix id σ)ᵀ =
      (M.submatrix (J.1.orderEmbOfFin J.2) (J'.1.orderEmbOfFin J'.2))ᵀ.submatrix σ id from rfl,
    Matrix.det_permute, Matrix.det_transpose]
  have hsgn : (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ r₀.1 := by
    have hfact : ∀ (k : ℕ) (hk : k < p + 1) (ρ : Equiv.Perm (Fin (p + 1))),
        (∀ u, ρ u = Fin.cons (α := fun _ => Fin (p + 1)) ⟨k, hk⟩ (Fin.succAbove ⟨k, hk⟩) u) →
        (Equiv.Perm.sign ρ : ℤ) = (-1 : ℤ) ^ k := by
      intro k
      induction k with
      | zero =>
        intro hk ρ hρ
        have hρ1 : ρ = 1 := Equiv.ext fun u => by
          rw [hρ u]; cases u using Fin.cases with
          | zero => simp
          | succ s =>
            simp only [Fin.cons_succ, Fin.succAbove]
            exact if_neg (by simp [Fin.lt_def])
        simp [hρ1]
      | succ k ihk =>
        intro hk ρ hρ
        let a' : Fin (p + 1) := ⟨k, by omega⟩
        let b' : Fin (p + 1) := ⟨k + 1, hk⟩
        have hab : a' ≠ b' := fun h => by have := congrArg Fin.val h; simp [a', b'] at this
        let ρ' : Equiv.Perm (Fin (p + 1)) := Equiv.swap a' b' * ρ
        have hρ'_eq : ∀ u, ρ' u = Fin.cons (α := fun _ => Fin (p + 1)) a' a'.succAbove u := by
          intro u
          change Equiv.swap a' b' (ρ u) = _
          rw [hρ u]
          cases u using Fin.cases with
          | zero => simp [a', b', Equiv.swap_apply_right]
          | succ s =>
            simp only [Fin.cons_succ, Fin.succAbove]
            by_cases hsk : s.1 < k
            · rw [if_pos (by change s.1 < k + 1; omega), if_pos (by change s.1 < k; omega)]
              exact Equiv.swap_apply_of_ne_of_ne
                (fun h => by have := congrArg Fin.val h; change s.1 = k at this; omega)
                (fun h => by have := congrArg Fin.val h; change s.1 = k + 1 at this; omega)
            · by_cases hse : s.1 = k
              · rw [if_pos (by change s.1 < k + 1; omega), if_neg (by change ¬ s.1 < k; omega)]
                have : s.castSucc = a' := Fin.ext hse
                rw [this, Equiv.swap_apply_left]; exact Fin.ext (by simp [b', hse])
              · rw [if_neg (by change ¬ s.1 < k + 1; omega), if_neg (by change ¬ s.1 < k; omega)]
                exact Equiv.swap_apply_of_ne_of_ne
                  (fun h => by have := congrArg Fin.val h; change s.1 + 1 = k at this; omega)
                  (fun h => by have := congrArg Fin.val h; change s.1 + 1 = k + 1 at this; omega)
        have hsig := ihk (by omega) ρ' hρ'_eq
        have hmul : ρ = Equiv.swap a' b' * ρ' := by
          simp only [ρ', ← mul_assoc, Equiv.swap_mul_self, one_mul]
        rw [hmul, map_mul, Equiv.Perm.sign_swap hab]
        simp only [Units.val_mul, Units.val_neg, Units.val_one, hsig, pow_succ]
        ring
    exact hfact r₀.1 r₀.2 σ fun _ => rfl
  have hk : kSign I.1 a = (-1 : ℂ) ^ r₀.1 := by
    rw [← kSign_insert I.1 a, show insert a I.1 = J'.1 from rfl, ← hr₀, kSign_orderEmb J'.1 J'.2 r₀]
  rw [hsgn, hk]; push_cast; rfl

private lemma extMat_koszulFlat_comm {q p nB nC : ℕ} (M : Matrix (Fin q) (Fin q) ℂ)
    (T : Tensor3 q nB nC) (w : SubFin q p × Fin nB → ℂ)
    (J : SubFin q (p + 1)) (c : Fin nC) :
    ∑ J' : SubFin q (p + 1), extMat (p + 1) M J J' * (koszulFlat p T).mulVec w (J', c) =
      (koszulFlat p (mapA M T)).mulVec
        (fun ⟨I, b⟩ => ∑ I' : SubFin q p, extMat p M I I' * w (I', b)) (J, c) := by
  classical
  -- Expand LHS: swap `J'` and `(I, a)` with `a ∉ I, insert a I = J'`.
  have hLHS : ∑ J' : SubFin q (p + 1), extMat (p + 1) M J J' * (koszulFlat p T).mulVec w (J', c) =
      ∑ I : SubFin q p, ∑ a : Fin q, ∑ b : Fin nB,
        (M.submatrix (J.1.orderEmbOfFin J.2) (Fin.cons a (I.1.orderEmbOfFin I.2))).det *
          T a b c * w (I, b) := by
    calc ∑ J' : SubFin q (p + 1), extMat (p + 1) M J J' * (koszulFlat p T).mulVec w (J', c)
        = ∑ J' : SubFin q (p + 1), ∑ I : SubFin q p, ∑ b : Fin nB, ∑ a : Fin q,
            if a ∉ I.1 ∧ insert a I.1 = J'.1 then
              extMat (p + 1) M J J' * (kSign I.1 a * T a b c * w (I, b))
            else 0 := by
          refine Finset.sum_congr rfl fun J' _ => ?_
          simp only [Matrix.mulVec, dotProduct, koszulFlat, Finset.mul_sum, Finset.sum_mul]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs
          · simp only [kSign]
          · simp
      _ = ∑ I : SubFin q p, ∑ b : Fin nB, ∑ a : Fin q, ∑ J' : SubFin q (p + 1),
            if a ∉ I.1 ∧ insert a I.1 = J'.1 then
              extMat (p + 1) M J J' * (kSign I.1 a * T a b c * w (I, b))
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ I : SubFin q p, ∑ b : Fin nB, ∑ a : Fin q,
            (M.submatrix (J.1.orderEmbOfFin J.2) (Fin.cons a (I.1.orderEmbOfFin I.2))).det *
              T a b c * w (I, b) := by
          refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a ∉ I.1
          · let J₀ : SubFin q (p + 1) := ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩
            rw [Finset.sum_eq_single J₀]
            · rw [if_pos ⟨ha, rfl⟩, det_cons_col_of_not_mem M J I ha]
              simp only [extMat, J₀]; ring
            · intro J' _ hne
              rw [if_neg fun ⟨_, hins⟩ => hne (Subtype.ext hins.symm)]
            · intro h; exact absurd (mem_univ J₀) h
          · push_neg at ha
            rw [Finset.sum_eq_zero fun J' _ => if_neg fun ⟨hnot, _⟩ => hnot ha]
            have hm : a ∈ Set.range (I.1.orderEmbOfFin I.2) := by
              rw [Finset.range_orderEmbOfFin]; exact ha
            obtain ⟨s, hs⟩ := hm
            have hd0 : (M.submatrix (J.1.orderEmbOfFin J.2)
                (Fin.cons a (I.1.orderEmbOfFin I.2))).det = 0 :=
              Matrix.det_zero_of_column_eq (Fin.succ_ne_zero s).symm fun u => by
                simp only [Matrix.submatrix_apply, Fin.cons_zero, Fin.cons_succ, hs]
            rw [hd0, zero_mul, zero_mul]
      _ = ∑ I : SubFin q p, ∑ a : Fin q, ∑ b : Fin nB,
            (M.submatrix (J.1.orderEmbOfFin J.2) (Fin.cons a (I.1.orderEmbOfFin I.2))).det *
              T a b c * w (I, b) :=
          Finset.sum_congr rfl fun I _ => Finset.sum_comm
  rw [hLHS]
  -- Apply Laplace expansion along column 0 on LHS.
  simp_rw [det_cons_col_expand M J]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  -- Now outer sum is `r : Fin (p + 1)`. Compare with RHS (`koszulFlat_mulVec_apply'`).
  rw [koszulFlat_mulVec_apply']
  let emb := J.1.orderEmbOfFin J.2
  let eJ : Fin (p + 1) ≃ {x : Fin q // x ∈ J.1} :=
    Equiv.ofBijective (fun r => ⟨emb r, Finset.orderEmbOfFin_mem J.1 J.2 r⟩)
      ⟨fun r₁ r₂ h => emb.injective (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by
         have hm : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
         obtain ⟨r, rfl⟩ := hm; exact ⟨r, rfl⟩⟩
  rw [← Fintype.sum_equiv eJ _ _ fun _ => rfl]
  have hL : (∑ b : Fin nB, ∑ a : Fin q, ∑ I : SubFin q p, ∑ r : Fin (p + 1),
        (-1 : ℂ) ^ r.1 * M (emb r) a *
          (M.submatrix ((J.1.erase (emb r)).orderEmbOfFin
            (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 r), J.2]; omega))
            (I.1.orderEmbOfFin I.2)).det * T a b c * w (I, b)) =
      ∑ r : Fin (p + 1), kSign J.1 (eJ r).1 *
        ∑ b : Fin nB, mapA M T (eJ r).1 b c *
          ∑ I' : SubFin q p, extMat p M
            (⟨J.1.erase (eJ r).1, by rw [Finset.card_erase_of_mem (eJ r).2, J.2]; omega⟩, b).1 I' *
            w (I', b) := by
    have hrot : (∑ b : Fin nB, ∑ a : Fin q, ∑ I : SubFin q p, ∑ r : Fin (p + 1),
          (-1 : ℂ) ^ r.1 * M (emb r) a *
            (M.submatrix ((J.1.erase (emb r)).orderEmbOfFin
              (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 r), J.2]; omega))
              (I.1.orderEmbOfFin I.2)).det * T a b c * w (I, b)) =
        ∑ r : Fin (p + 1), ∑ b : Fin nB, ∑ a : Fin q, ∑ I : SubFin q p,
          (-1 : ℂ) ^ r.1 * M (emb r) a *
            (M.submatrix ((J.1.erase (emb r)).orderEmbOfFin
              (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 r), J.2]; omega))
              (I.1.orderEmbOfFin I.2)).det * T a b c * w (I, b) := by
      calc _ = ∑ b, ∑ a, ∑ r, ∑ I, _ := Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b, ∑ r, ∑ a, ∑ I, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hrot]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [eJ, Equiv.ofBijective_apply]
    rw [kSign_orderEmb J.1 J.2 r]
    simp only [mapA, extMat, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun I _ => by ring
  rw [← hL]

private lemma finrank_ker_koszulFlat_mapA {q p nB nC : ℕ}
    (M : Matrix (Fin q) (Fin q) ℂ) (hM : IsUnit M.det) (T : Tensor3 q nB nC) :
    Module.finrank ℂ (LinearMap.ker (koszulFlat p (mapA M T)).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (koszulFlat p T).mulVecLin) := by
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hM
  let Minv := M⁻¹
  have hL : Minv * M = 1 := Matrix.nonsing_inv_mul M hM
  have hR : M * Minv = 1 := Matrix.mul_nonsing_inv M hM
  let eB : (SubFin q p × Fin nB → ℂ) ≃ₗ[ℂ] (SubFin q p × Fin nB → ℂ) :=
    { toFun := fun w ⟨I, b⟩ => ∑ I' : SubFin q p, extMat p M I I' * w (I', b)
      invFun := fun w ⟨I, b⟩ => ∑ I' : SubFin q p, extMat p Minv I I' * w (I', b)
      map_add' := fun _ _ => funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => funext fun _ => by simp [Finset.mul_sum, mul_left_comm]
      left_inv := fun w => funext fun ⟨I, b⟩ => by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hmul : ∀ K : SubFin q p,
            ∑ I' : SubFin q p, extMat p Minv I I' * (extMat p M I' K * w (K, b)) =
              (if I = K then 1 else 0) * w (K, b) := fun K => by
          rw [show (∑ I' : SubFin q p, extMat p Minv I I' * (extMat p M I' K * w (K, b))) =
              (extMat p Minv * extMat p M) I K * w (K, b) by
            rw [Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring]
          rw [← extMat_mul, hL, extMat_one, Matrix.one_apply]
        simp_rw [hmul]; simp
      right_inv := fun w => funext fun ⟨I, b⟩ => by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hmul : ∀ K : SubFin q p,
            ∑ I' : SubFin q p, extMat p M I I' * (extMat p Minv I' K * w (K, b)) =
              (if I = K then 1 else 0) * w (K, b) := fun K => by
          rw [show (∑ I' : SubFin q p, extMat p M I I' * (extMat p Minv I' K * w (K, b))) =
              (extMat p M * extMat p Minv) I K * w (K, b) by
            rw [Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring]
          rw [← extMat_mul, hR, extMat_one, Matrix.one_apply]
        simp_rw [hmul]; simp }
  let eC : (SubFin q (p + 1) × Fin nC → ℂ) ≃ₗ[ℂ] (SubFin q (p + 1) × Fin nC → ℂ) :=
    { toFun := fun y ⟨J, c⟩ => ∑ J' : SubFin q (p + 1), extMat (p + 1) M J J' * y (J', c)
      invFun := fun y ⟨J, c⟩ => ∑ J' : SubFin q (p + 1), extMat (p + 1) Minv J J' * y (J', c)
      map_add' := fun _ _ => funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => funext fun _ => by simp [Finset.mul_sum, mul_left_comm]
      left_inv := fun y => funext fun ⟨J, c⟩ => by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hmul : ∀ K : SubFin q (p + 1),
            ∑ J' : SubFin q (p + 1), extMat (p + 1) Minv J J' * (extMat (p + 1) M J' K * y (K, c)) =
              (if J = K then 1 else 0) * y (K, c) := fun K => by
          rw [show (∑ J' : SubFin q (p + 1), extMat (p + 1) Minv J J' * (extMat (p + 1) M J' K * y (K, c))) =
              (extMat (p + 1) Minv * extMat (p + 1) M) J K * y (K, c) by
            rw [Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring]
          rw [← extMat_mul, hL, extMat_one, Matrix.one_apply]
        simp_rw [hmul]; simp
      right_inv := fun y => funext fun ⟨J, c⟩ => by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hmul : ∀ K : SubFin q (p + 1),
            ∑ J' : SubFin q (p + 1), extMat (p + 1) M J J' * (extMat (p + 1) Minv J' K * y (K, c)) =
              (if J = K then 1 else 0) * y (K, c) := fun K => by
          rw [show (∑ J' : SubFin q (p + 1), extMat (p + 1) M J J' * (extMat (p + 1) Minv J' K * y (K, c))) =
              (extMat (p + 1) M * extMat (p + 1) Minv) J K * y (K, c) by
            rw [Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring]
          rw [← extMat_mul, hR, extMat_one, Matrix.one_apply]
        simp_rw [hmul]; simp }
  have hcomm : ∀ w, eC ((koszulFlat p T).mulVecLin w) = (koszulFlat p (mapA M T)).mulVecLin (eB w) :=
    fun w => funext fun ⟨J, c⟩ => extMat_koszulFlat_comm M T w J c
  let eKer : LinearMap.ker (koszulFlat p T).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker (koszulFlat p (mapA M T)).mulVecLin :=
    { toFun := fun ⟨w, hw⟩ => ⟨eB w, by
        rw [LinearMap.mem_ker, ← hcomm w, LinearMap.mem_ker.mp hw, map_zero]⟩
      invFun := fun ⟨u, hu⟩ => ⟨eB.symm u, by
        rw [LinearMap.mem_ker]
        apply eC.injective
        rw [hcomm (eB.symm u), eB.apply_symm_apply, LinearMap.mem_ker.mp hu, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (eB.map_add _ _)
      map_smul' := fun _ _ => Subtype.ext (eB.map_smul _ _)
      left_inv := fun ⟨w, _⟩ => Subtype.ext (eB.symm_apply_apply w)
      right_inv := fun ⟨u, _⟩ => Subtype.ext (eB.apply_symm_apply u) }
  exact (LinearEquiv.finrank_eq eKer).symm

/-! ## Section 3: Truncated `r`-Jet Hermite--Vandermonde Tensor `T_{q, b}^α` -/

/-- Prefix sum of block sizes strictly before `j`. -/
def blockOffset {r : ℕ} (b : Fin (r + 1) → ℕ) (j : Fin (r + 1)) : ℕ :=
  ∑ i ∈ univ.filter (fun i : Fin (r + 1) => i < j), b i

private lemma blockOffset_add_lt {r n : ℕ} (b : Fin (r + 1) → ℕ) (hb : ∑ i, b i = n)
    (j : Fin (r + 1)) (k : Fin (b j)) : blockOffset b j + k.1 < n := by
  have hle : blockOffset b j + b j ≤ ∑ i : Fin (r + 1), b i := by
    have hdisj : j ∉ univ.filter (fun i : Fin (r + 1) => i < j) := by simp
    calc blockOffset b j + b j
        = ∑ i ∈ insert j (univ.filter fun i : Fin (r + 1) => i < j), b i := by
          rw [Finset.sum_insert hdisj]; dsimp [blockOffset]; ring
      _ ≤ ∑ i : Fin (r + 1), b i :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  omega

/-- Canonical prefix-sum bijection `(Σ j : Fin (r + 1), Fin (b j)) ≃ Fin n`. -/
def sigmaFinEquiv {r n : ℕ} (b : Fin (r + 1) → ℕ) (hb : ∑ i, b i = n) :
    (Σ j : Fin (r + 1), Fin (b j)) ≃ Fin n :=
  Equiv.ofBijective
    (fun ⟨j, k⟩ => ⟨blockOffset b j + k.1, blockOffset_add_lt b hb j k⟩)
    (by
      have hcard : Fintype.card (Σ j : Fin (r + 1), Fin (b j)) = Fintype.card (Fin n) := by
        simp [Fintype.card_sigma, hb]
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
      rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ heq
      have hval : blockOffset b j₁ + k₁.1 = blockOffset b j₂ + k₂.1 := congrArg Fin.val heq
      have hlt_off : ∀ {i j : Fin (r + 1)}, i < j → blockOffset b i + b i ≤ blockOffset b j := by
        intro i j hij
        have hsub : insert i (univ.filter fun t : Fin (r + 1) => t < i) ⊆
            univ.filter fun t : Fin (r + 1) => t < j := by
          intro t ht
          simp only [mem_insert, mem_filter, mem_univ, true_and] at ht ⊢
          rcases ht with rfl | hti
          · exact hij
          · exact lt_trans hti hij
        have hnd : i ∉ univ.filter (fun t : Fin (r + 1) => t < i) := by simp
        calc blockOffset b i + b i
            = ∑ t ∈ insert i (univ.filter fun t : Fin (r + 1) => t < i), b t := by
              rw [Finset.sum_insert hnd]; dsimp [blockOffset]; ring
          _ ≤ ∑ t ∈ univ.filter (fun t : Fin (r + 1) => t < j), b t :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have := hlt_off hlt; omega
      · have hval' : k₁.1 = k₂.1 := by
          change blockOffset b j₁ + k₁.1 = blockOffset b j₁ + k₂.1 at hval; omega
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hval'))
      · have := hlt_off hgt; omega)

/-- Truncated `r`-jet Hermite--Vandermonde tensor `T_{q, b}^α ∈ ℂ^q ⊗ ℂ^n ⊗ ℂ^n`. -/
def jetTensor (q r n : ℕ) (α : Fin q → ℂ) (b : Fin (r + 1) → ℕ) (hb : ∑ i, b i = n) :
    Tensor3 q n n :=
  fun a m c =>
    let jc := (sigmaFinEquiv b hb).symm c
    (Polynomial.derivative^[jc.1.1] (Polynomial.X ^ m.1)).eval (α a) * (α a) ^ jc.2.1

private lemma jetTensor_apply_sigma {q r n : ℕ} (α : Fin q → ℂ) (b : Fin (r + 1) → ℕ)
    (hb : ∑ i, b i = n) (a : Fin q) (m : Fin n) (j : Fin (r + 1)) (k : Fin (b j)) :
    jetTensor q r n α b hb a m (sigmaFinEquiv b hb ⟨j, k⟩) =
      (Polynomial.derivative^[j.1] (Polynomial.X ^ m.1)).eval (α a) * (α a) ^ k.1 := by
  dsimp only [jetTensor]
  rw [Equiv.symm_apply_apply]

/-- `jetTensor` with `r = 1, b = ![p+1, p], α a = a.1` equals `lovitzS p`. -/
lemma jetTensor_eq_lovitzS (p : ℕ) :
    jetTensor (2 * p + 1) 1 (2 * p + 1) (fun a => (a.1 : ℂ)) ![p + 1, p]
      (by simp [Fin.sum_univ_two]; omega) = lovitzS p := by
  have hb : ∑ i : Fin 2, (![p + 1, p] : Fin 2 → ℕ) i = 2 * p + 1 := by
    simp [Fin.sum_univ_two]; omega
  funext a m c
  by_cases hc : c.1 < p + 1
  · have hsig : sigmaFinEquiv ![p + 1, p] hb ⟨0, ⟨c.1, hc⟩⟩ = c := by
      apply Fin.ext
      change blockOffset ![p + 1, p] 0 + c.1 = c.1
      have : blockOffset ![p + 1, p] 0 = 0 := by simp [blockOffset]
      omega
    conv_lhs => rw [← hsig]
    rw [jetTensor_apply_sigma]
    simp [lovitzS, hc]
  · have hc' : c.1 - (p + 1) < p := by omega
    have hsig : sigmaFinEquiv ![p + 1, p] hb ⟨1, ⟨c.1 - (p + 1), hc'⟩⟩ = c := by
      apply Fin.ext
      change blockOffset ![p + 1, p] 1 + (c.1 - (p + 1)) = c.1
      have h1 : univ.filter (fun i : Fin 2 => i < 1) = {0} := by
        ext i; fin_cases i <;> decide
      have : blockOffset ![p + 1, p] 1 = p + 1 := by
        dsimp only [blockOffset]; rw [h1, Finset.sum_singleton]; rfl
      omega
    conv_lhs => rw [← hsig]
    rw [jetTensor_apply_sigma]
    simp only [lovitzS, hc, ↓reduceIte, Fin.val_one, Function.iterate_one,
      Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    cases hm : m.1 with
    | zero => simp
    | succ t => simp

/-- Helper: polynomial encoding of a coefficient vector `u : Fin n → ℂ`. -/
def polyOfVec {n : ℕ} (u : Fin n → ℂ) : ℂ[X] :=
  ∑ m : Fin n, Polynomial.C (u m) * Polynomial.X ^ m.1

lemma polyOfVec_mem_degreeLT {n : ℕ} (u : Fin n → ℂ) :
    polyOfVec u ∈ Polynomial.degreeLT ℂ n :=
  ((poly_to_coeff_equiv n) u).2

lemma polyOfVec_deriv_eval {n : ℕ} (u : Fin n → ℂ) (j : ℕ) (x : ℂ) :
    (Polynomial.derivative^[j] (polyOfVec u)).eval x =
      ∑ m : Fin n, (Polynomial.derivative^[j] (Polynomial.X ^ m.1)).eval x * u m := by
  simp only [polyOfVec, deriv_iter_sum, deriv_iter_C_mul, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C]
  refine Finset.sum_congr rfl fun m _ => mul_comm _ _

lemma jet_mulVec_sigma {q r n p : ℕ} (α : Fin q → ℂ) (b : Fin (r + 1) → ℕ)
    (hb : ∑ i, b i = n) (w : SubFin q p × Fin n → ℂ)
    (J : SubFin q (p + 1)) (j : Fin (r + 1)) (k : Fin (b j)) :
    (koszulFlat p (jetTensor q r n α b hb)).mulVec w (J, sigmaFinEquiv b hb ⟨j, k⟩) =
      ∑ a : {x : Fin q // x ∈ J.1}, kSign J.1 a.1 *
        (Polynomial.derivative^[j.1]
          (polyOfVec (fun m => w (⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩, m)))).eval (α a.1) *
        (α a.1) ^ k.1 := by
  rw [koszulFlat_mulVec_apply']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [polyOfVec_deriv_eval]
  calc kSign J.1 a.1 * ∑ i : Fin n, jetTensor q r n α b hb a.1 i (sigmaFinEquiv b hb ⟨j, k⟩) *
          w (⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩, i)
      = kSign J.1 a.1 * ∑ i : Fin n, ((Polynomial.derivative^[j.1] (Polynomial.X ^ i.1)).eval (α a.1) *
          w (⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩, i)) * (α a.1) ^ k.1 := by
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [jetTensor_apply_sigma]; ring
    _ = kSign J.1 a.1 * ((∑ i : Fin n, (Polynomial.derivative^[j.1] (Polynomial.X ^ i.1)).eval (α a.1) *
          w (⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩, i)) * (α a.1) ^ k.1) := by
        rw [← Finset.sum_mul]
    _ = (kSign J.1 a.1 * ∑ i : Fin n, (Polynomial.derivative^[j.1] (Polynomial.X ^ i.1)).eval (α a.1) *
          w (⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩, i)) * (α a.1) ^ k.1 := by
        ring

/-! ## Section 4: Theorem 3.3 (Structure of `r`-Jet Hermite--Vandermonde Koszul Flattenings) -/

/-- **Theorem 3.3(1) (Upper block cap).** -/
theorem theorem_3_3_part1 {p r n : ℕ} (α : Fin (2 * p + 1) → ℂ)
    (b : Fin (r + 1) → ℕ) (hb : ∑ i, b i = n) :
    Nat.choose (2 * p + 1) (p + 1) * (∑ j : Fin (r + 1), (b j - (p + 1))) ≤
      Module.finrank ℂ (LinearMap.ker (koszulFlat p (jetTensor (2 * p + 1) r n α b hb)).mulVecLin) := by
  classical
  let q := 2 * p + 1
  let eB := sigmaFinEquiv b hb
  let V (J : SubFin q (p + 1)) (j : Fin (r + 1)) : Submodule ℂ (Fin (b j) → ℂ) :=
    Submodule.span ℂ (Set.range fun a : {x : Fin q // x ∈ J.1} => fun k : Fin (b j) => (α a.1) ^ k.1)
  have hV_le : ∀ J j, Module.finrank ℂ (V J j) ≤ min (b j) (p + 1) := by
    intro J j
    refine le_min ?_ ?_
    · exact (Submodule.finrank_le (V J j)).trans (by simp)
    · calc Module.finrank ℂ (V J j)
          ≤ (Set.range fun a : {x : Fin q // x ∈ J.1} => fun k : Fin (b j) => (α a.1) ^ k.1).toFinset.card :=
            finrank_span_le_card _
        _ ≤ Fintype.card {x : Fin q // x ∈ J.1} := by
            rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
        _ = J.1.card := Fintype.card_coe J.1
        _ = p + 1 := J.2
  let W : Submodule ℂ (SubFin q (p + 1) × Fin n → ℂ) :=
    { carrier := {y | ∀ (J : SubFin q (p + 1)) (j : Fin (r + 1)),
        (fun k : Fin (b j) => y (J, eB ⟨j, k⟩)) ∈ V J j}
      add_mem' := fun ha hb' J j => Submodule.add_mem _ (ha J j) (hb' J j)
      zero_mem' := fun J j => Submodule.zero_mem _
      smul_mem' := fun c _ hx J j => Submodule.smul_mem _ c (hx J j) }
  have hrange_le : LinearMap.range (koszulFlat p (jetTensor q r n α b hb)).mulVecLin ≤ W := by
    rintro _ ⟨w, rfl⟩ J j
    change (fun k : Fin (b j) =>
      (koszulFlat p (jetTensor q r n α b hb)).mulVec w (J, eB ⟨j, k⟩)) ∈ V J j
    have heq : (fun k : Fin (b j) =>
        (koszulFlat p (jetTensor q r n α b hb)).mulVec w (J, eB ⟨j, k⟩)) =
      ∑ a : {x : Fin q // x ∈ J.1},
        (kSign J.1 a.1 * (Polynomial.derivative^[j.1]
          (polyOfVec (fun m => w (⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩, m)))).eval (α a.1)) •
          (fun k : Fin (b j) => (α a.1) ^ k.1) := by
      funext k
      rw [jet_mulVec_sigma]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [heq]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  let eW : W ≃ₗ[ℂ] (∀ (J : SubFin q (p + 1)) (j : Fin (r + 1)), V J j) :=
    { toFun := fun ⟨y, hy⟩ J j => ⟨fun k => y (J, eB ⟨j, k⟩), hy J j⟩
      invFun := fun f => ⟨fun ⟨J, c⟩ => (f J (eB.symm c).1).1 (eB.symm c).2,
        fun J j => by
          have : (fun k : Fin (b j) => (f J (eB.symm (eB ⟨j, k⟩)).1).1 (eB.symm (eB ⟨j, k⟩)).2) =
            (f J j).1 := by
            funext k
            have hinv : eB.symm (eB ⟨j, k⟩) = ⟨j, k⟩ := eB.symm_apply_apply ⟨j, k⟩
            rw [hinv]
          rw [this]; exact (f J j).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨y, _⟩ => Subtype.ext (funext fun ⟨J, c⟩ => by simp)
      right_inv := fun f => funext fun J => funext fun j => Subtype.ext (funext fun k => by
        have hinv : eB.symm (eB ⟨j, k⟩) = ⟨j, k⟩ := eB.symm_apply_apply ⟨j, k⟩
        dsimp only; rw [hinv]) }
  have hW_fin : Module.finrank ℂ W ≤ Nat.choose q (p + 1) * ∑ j : Fin (r + 1), min (b j) (p + 1) := by
    rw [LinearEquiv.finrank_eq eW, Module.finrank_pi_fintype]
    calc ∑ J : SubFin q (p + 1), Module.finrank ℂ (∀ j : Fin (r + 1), V J j)
        = ∑ J : SubFin q (p + 1), ∑ j : Fin (r + 1), Module.finrank ℂ (V J j) :=
          Finset.sum_congr rfl fun J _ => Module.finrank_pi_fintype ℂ
      _ ≤ ∑ _J : SubFin q (p + 1), ∑ j : Fin (r + 1), min (b j) (p + 1) :=
          Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun j _ => hV_le J j
      _ = Nat.choose q (p + 1) * ∑ j : Fin (r + 1), min (b j) (p + 1) := by
          rw [Finset.sum_const, Finset.card_univ, card_subFin', smul_eq_mul]
  have hrn := LinearMap.finrank_range_add_finrank_ker (koszulFlat p (jetTensor q r n α b hb)).mulVecLin
  have hdom : Module.finrank ℂ (SubFin q p × Fin n → ℂ) = Nat.choose q (p + 1) * n := by
    rw [Module.finrank_pi, Fintype.card_prod, card_subFin', Fintype.card_fin, choose_central_eq' p]
  have hrk_le : Module.finrank ℂ (LinearMap.range (koszulFlat p (jetTensor q r n α b hb)).mulVecLin) ≤
      Nat.choose q (p + 1) * ∑ j : Fin (r + 1), min (b j) (p + 1) :=
    (Submodule.finrank_mono hrange_le).trans hW_fin
  have hsum_eq : (∑ j : Fin (r + 1), min (b j) (p + 1)) + ∑ j : Fin (r + 1), (b j - (p + 1)) = n := by
    rw [← Finset.sum_add_distrib, ← hb]
    refine Finset.sum_congr rfl fun j _ => by omega
  have hmul : Nat.choose q (p + 1) * (∑ j : Fin (r + 1), min (b j) (p + 1)) +
      Nat.choose q (p + 1) * (∑ j : Fin (r + 1), (b j - (p + 1))) = Nat.choose q (p + 1) * n := by
    rw [← mul_add, hsum_eq]
  change Nat.choose q (p + 1) * _ ≤ Module.finrank ℂ (LinearMap.ker (koszulFlat p (jetTensor q r n α b hb)).mulVecLin)
  omega

/-- Helper: `h(D) = min(q, max_{0 ≤ j ≤ min(r, D)} (D - j + b_j))` in `ℕ` (exact match to `min(q, D + max(b_j - j))`). -/
def hOfD (q r : ℕ) (b : Fin (r + 1) → ℕ) (D : ℕ) : ℕ :=
  min q ((univ.filter fun j : Fin (r + 1) => j.1 ≤ D).sup fun j => D - j.1 + b j)

private lemma natDegree_deriv_iter_X_pow_le (m j : ℕ) :
    (Polynomial.derivative^[j] (Polynomial.X ^ m : ℂ[X])).natDegree ≤ m - j := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases m with
    | zero => simp
    | succ m =>
      rw [Polynomial.derivative_X_pow, deriv_iter_C_mul]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      have := ih m; simp only [Nat.add_sub_cancel]; omega

private lemma deriv_iter_X_pow_eq_zero_of_lt {m j : ℕ} (h : m < j) :
    Polynomial.derivative^[j] (Polynomial.X ^ m : ℂ[X]) = 0 := by
  induction j generalizing m with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases m with
    | zero => simp
    | succ m =>
      rw [Polynomial.derivative_X_pow, deriv_iter_C_mul, ih (by omega), mul_zero]

private lemma jet_vandermonde_zero_above {p r n : ℕ} {α : Fin (2 * p + 1) → ℂ}
    (hα : Function.Injective α) (b : Fin (r + 1) → ℕ) (hb : ∑ i, b i = n)
    {h : ℕ} (hh : h ≤ 2 * p + 1) (m : Fin n) (j : Fin (r + 1)) (k : Fin (b j))
    (hdeg : m.1 - j.1 + k.1 < h) :
    let V := Matrix.vandermonde α
    ∀ i : Fin (2 * p + 1), h ≤ i.1 →
      mapA V⁻¹ (jetTensor (2 * p + 1) r n α b hb) i m (sigmaFinEquiv b hb ⟨j, k⟩) = 0 := by
  intro V i hi
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hα
  have hmul : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (Ne.isUnit hdet)
  simp only [mapA, jetTensor_apply_sigma]
  by_cases hjm : m.1 < j.1
  · simp [deriv_iter_X_pow_eq_zero_of_lt hjm]
  · let P : ℂ[X] := Polynomial.derivative^[j.1] (Polynomial.X ^ m.1) * Polynomial.X ^ k.1
    have hPdeg : P.natDegree < h := by
      refine lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans ?_) hdeg
      have := natDegree_deriv_iter_X_pow_le m.1 j.1
      rw [Polynomial.natDegree_X_pow]; omega
    have hPexp : ∀ a : Fin (2 * p + 1),
        (Polynomial.derivative^[j.1] (Polynomial.X ^ m.1)).eval (α a) * (α a) ^ k.1 =
          ∑ t ∈ Finset.range h, P.coeff t * (α a) ^ t := by
      intro a
      rw [show (Polynomial.derivative^[j.1] (Polynomial.X ^ m.1)).eval (α a) * (α a) ^ k.1 =
        P.eval (α a) by simp [P]]
      rw [Polynomial.eval_eq_sum_range' hPdeg]
    simp_rw [hPexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hth : t < h := Finset.mem_range.mp ht
    have hsum : ∑ a : Fin (2 * p + 1), V⁻¹ i a * (P.coeff t * (α a) ^ t) =
        P.coeff t * (V⁻¹ * V) i ⟨t, lt_of_lt_of_le hth hh⟩ := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [V, Matrix.vandermonde_apply]; ring
    rw [hsum, hmul, Matrix.one_apply, if_neg (fun heq : i = ⟨t, lt_of_lt_of_le hth hh⟩ => by
      have : i.1 = t := congrArg Fin.val heq; omega), mul_zero]

/-- **Theorem 3.3(2a) (Explicit kernel lower bound for `b_0 ≤ p`).** -/
theorem theorem_3_3_part2_subspace {p r n : ℕ} {α : Fin (2 * p + 1) → ℂ}
    (hα : Function.Injective α) (b : Fin (r + 1) → ℕ) (hb : ∑ i, b i = n)
    (hb0_pos : 0 < b 0) (hb0 : b 0 ≤ p) :
    Nat.choose (2 * p + 1 - b 0) (p - b 0) ≤
      Module.finrank ℂ (LinearMap.ker (koszulFlat p (jetTensor (2 * p + 1) r n α b hb)).mulVecLin) ∧
    1 ≤ Nat.choose (2 * p + 1 - b 0) (p - b 0) := by
  classical
  let q := 2 * p + 1
  have hq_pos : 0 < n := by
    have : b 0 ≤ ∑ i : Fin (r + 1), b i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ 0)
    omega
  let V := Matrix.vandermonde α
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hα
  rw [← finrank_ker_koszulFlat_mapA V⁻¹ (by
    rw [Matrix.det_nonsing_inv, isUnit_iff_ne_zero, Ring.inverse_eq_inv]; exact inv_ne_zero hdet) _]
  let T' := mapA V⁻¹ (jetTensor q r n α b hb)
  have hT'_zero : ∀ (i : Fin q) (c : Fin n), b 0 ≤ i.1 → T' i ⟨0, hq_pos⟩ c = 0 := by
    intro i c hi
    let jc := (sigmaFinEquiv b hb).symm c
    have hc_eq : c = sigmaFinEquiv b hb jc := ((sigmaFinEquiv b hb).apply_symm_apply c).symm
    rw [hc_eq]
    by_cases hj : jc.1 = 0
    · rcases jc with ⟨j, k⟩
      dsimp only at hj; subst hj
      exact jet_vandermonde_zero_above hα b hb (by omega) ⟨0, hq_pos⟩ 0 k (by have := k.2; change 0 - 0 + k.1 < b 0; omega) i hi
    · have hjpos : 0 < jc.1.1 := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
      simp only [T', mapA]
      have hd0 : Polynomial.derivative^[jc.1.1] (Polynomial.X ^ 0 : ℂ[X]) = 0 :=
        deriv_iter_X_pow_eq_zero_of_lt hjpos
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [jetTensor_apply_sigma α b hb a ⟨0, hq_pos⟩ jc.1 jc.2, hd0, Polynomial.eval_zero, zero_mul, mul_zero]
  let S0 : Finset (Fin q) := univ.filter fun i : Fin q => i.1 < b 0
  let S1 : Finset (Fin q) := univ.filter fun i : Fin q => b 0 ≤ i.1
  have hS0_card : S0.card = b 0 := by
    have : S0 = (Finset.range (b 0)).attach.image fun t => ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩ := by
      ext i; simp only [S0, mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_range]
      exact ⟨fun h => ⟨i.1, h, Fin.ext rfl⟩, fun ⟨t, ht, he⟩ => he ▸ ht⟩
    rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  have hS1_card : S1.card = q - b 0 := by
    have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hun : S0 ∪ S1 = univ := by ext i; simp [S0, S1]; omega
    have := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin, hS0_card] at this
    omega
  let Ks := Finset.powersetCard (p - b 0) S1
  have hKs_card : Ks.card = Nat.choose (q - b 0) (p - b 0) := by
    rw [Finset.card_powersetCard, hS1_card]
  have hsub_disj : ∀ K ∈ Ks, Disjoint S0 K := fun K hK =>
    Finset.disjoint_left.mpr fun i hiS hiK => by
      have h1 : i.1 < b 0 := (Finset.mem_filter.mp hiS).2
      have h2 : b 0 ≤ i.1 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hK).1 hiK)).2
      omega
  let basisIdx (K : Ks) : SubFin q p × Fin n :=
    (⟨S0 ∪ K.1, by
      rw [Finset.card_union_of_disjoint (hsub_disj K.1 K.2), hS0_card,
        (Finset.mem_powersetCard.mp K.2).2]; omega⟩, ⟨0, hq_pos⟩)
  let basisVec (K : Ks) : SubFin q p × Fin n → ℂ := Pi.single (basisIdx K) 1
  have hmem_ker : ∀ K : Ks, basisVec K ∈ LinearMap.ker (koszulFlat p T').mulVecLin := by
    intro K
    rw [LinearMap.mem_ker]
    funext ⟨J, c⟩
    change (koszulFlat p T').mulVec (basisVec K) (J, c) = 0
    rw [koszulFlat_mulVec_apply']
    refine Finset.sum_eq_zero fun ⟨a, ha⟩ _ => ?_
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => ?_)
    by_cases hpair : (⟨J.1.erase a, by rw [Finset.card_erase_of_mem ha, J.2]; omega⟩, m) = basisIdx K
    · have hm0 : m = ⟨0, hq_pos⟩ := congrArg Prod.snd hpair
      have hIeq : J.1.erase a = S0 ∪ K.1 := congrArg (fun x => x.1.1) hpair
      have ha_ge : b 0 ≤ a.1 := by
        by_contra hlt; push_neg at hlt
        have haS0 : a ∈ S0 := Finset.mem_filter.mpr ⟨mem_univ _, hlt⟩
        have : a ∈ J.1.erase a := hIeq ▸ Finset.mem_union_left K.1 haS0
        exact Finset.notMem_erase a J.1 this
      rw [hm0, hT'_zero a c ha_ge, zero_mul]
    · simp [basisVec, Pi.single_eq_of_ne hpair]
  have hli : LinearIndependent ℂ (fun K : Ks => (⟨basisVec K, hmem_ker K⟩ :
      LinearMap.ker (koszulFlat p T').mulVecLin)) := by
    rw [Fintype.linearIndependent_iff]
    intro coef hc K
    have h0 := congrFun (congrArg Subtype.val hc) (basisIdx K)
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, basisVec] at h0
    rw [Finset.sum_eq_single K] at h0
    · simpa using h0
    · intro K' _ hne
      have hidx : basisIdx K ≠ basisIdx K' := by
        intro heq
        have hU : S0 ∪ K.1 = S0 ∪ K'.1 := congrArg (fun x => x.1.1) heq
        have hKeq : K.1 = K'.1 := by
          ext x
          have hx := Finset.ext_iff.mp hU x
          by_cases hx0 : x ∈ S0
          · have h1 : x ∉ K.1 := Finset.disjoint_left.mp (hsub_disj K.1 K.2) hx0
            have h2 : x ∉ K'.1 := Finset.disjoint_left.mp (hsub_disj K'.1 K'.2) hx0
            simp [h1, h2]
          · simpa [hx0] using hx
        exact hne (Subtype.ext hKeq.symm)
      simp [Pi.single_eq_of_ne hidx]
    · intro h; exact absurd (mem_univ K) h
  refine ⟨?_, Nat.choose_pos (by omega)⟩
  calc Nat.choose (q - b 0) (p - b 0)
      = Fintype.card Ks := by rw [Fintype.card_coe, hKs_card]
    _ = Module.finrank ℂ (Submodule.span ℂ (Set.range fun K : Ks =>
          (⟨basisVec K, hmem_ker K⟩ : LinearMap.ker (koszulFlat p T').mulVecLin))) :=
        (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank ℂ (LinearMap.ker (koszulFlat p T').mulVecLin) :=
        Submodule.finrank_le _

/-- **Theorem 3.3(2b) (General Vandermonde flag-filtration bound, with `h(D)` clamped to `q`).** -/
theorem theorem_3_3_part2_flag {p r n : ℕ} {α : Fin (2 * p + 1) → ℂ}
    (hα : Function.Injective α) (b : Fin (r + 1) → ℕ) (hb : ∑ i, b i = n)
    (D : ℕ) (hD : D < n) :
    let h := hOfD (2 * p + 1) r b D
    (Nat.choose h p * (D + 1) : ℤ) -
        (Nat.choose h (p + 1) * ∑ j ∈ univ.filter (fun j : Fin (r + 1) => j.1 ≤ D), b j : ℤ) ≤
      (Module.finrank ℂ (LinearMap.ker (koszulFlat p (jetTensor (2 * p + 1) r n α b hb)).mulVecLin) : ℤ) := by
  classical
  intro h
  let q := 2 * p + 1
  have hh_le : h ≤ q := Nat.min_le_left _ _
  let V := Matrix.vandermonde α
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hα
  rw [← finrank_ker_koszulFlat_mapA V⁻¹ (by
    rw [Matrix.det_nonsing_inv, isUnit_iff_ne_zero, Ring.inverse_eq_inv]; exact inv_ne_zero hdet) _]
  let T' := mapA V⁻¹ (jetTensor q r n α b hb)
  let domIdx := {x : SubFin q p × Fin n // (∀ i ∈ x.1.1, i.1 < h) ∧ x.2.1 ≤ D}
  let codIdx := {y : SubFin q (p + 1) × Fin n //
    (∀ i ∈ y.1.1, i.1 < h) ∧ ((sigmaFinEquiv b hb).symm y.2).1.1 ≤ D}
  let U : Submodule ℂ (SubFin q p × Fin n → ℂ) :=
    { carrier := {w | ∀ x, ¬ ((∀ i ∈ x.1.1, i.1 < h) ∧ x.2.1 ≤ D) → w x = 0}
      add_mem' := fun ha hb' x hx => by simp [ha x hx, hb' x hx]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun _ _ ha x hx => by simp [ha x hx] }
  let Y : Submodule ℂ (SubFin q (p + 1) × Fin n → ℂ) :=
    { carrier := {y | ∀ z, ¬ ((∀ i ∈ z.1.1, i.1 < h) ∧ ((sigmaFinEquiv b hb).symm z.2).1.1 ≤ D) → y z = 0}
      add_mem' := fun ha hb' z hz => by simp [ha z hz, hb' z hz]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun _ _ ha z hz => by simp [ha z hz] }
  have hmaps' : ∀ w ∈ U, (koszulFlat p T').mulVecLin w ∈ Y := by
    intro w hw ⟨J, c⟩ hbad
    change (koszulFlat p T').mulVec w (J, c) = 0
    rw [koszulFlat_mulVec_apply']
    refine Finset.sum_eq_zero fun ⟨a, ha⟩ _ => ?_
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => ?_)
    by_cases hmD : m.1 ≤ D
    · by_cases hI : ∀ i ∈ J.1.erase a, i.1 < h
      · let jc := (sigmaFinEquiv b hb).symm c
        have hc_eq : c = sigmaFinEquiv b hb jc := ((sigmaFinEquiv b hb).apply_symm_apply c).symm
        by_cases hjm : m.1 < jc.1.1
        · have hd0 : Polynomial.derivative^[jc.1.1] (Polynomial.X ^ m.1 : ℂ[X]) = 0 :=
            deriv_iter_X_pow_eq_zero_of_lt hjm
          have hT0 : T' a m c = 0 := by
            rw [hc_eq]; simp only [T', mapA]
            exact Finset.sum_eq_zero fun x _ => by
              rw [jetTensor_apply_sigma, hd0, Polynomial.eval_zero, zero_mul, mul_zero]
          rw [hT0, zero_mul]
        · have ha_ge : h ≤ a.1 := by
            by_contra hlt; push_neg at hlt
            apply hbad
            refine ⟨fun i hi => ?_, by change jc.1.1 ≤ D; omega⟩
            by_cases hia : i = a
            · exact hia ▸ hlt
            · exact hI i (Finset.mem_erase.mpr ⟨hia, hi⟩)
          have hsup : D - jc.1.1 + b jc.1 ≤
              (univ.filter fun j : Fin (r + 1) => j.1 ≤ D).sup fun j => D - j.1 + b j :=
            Finset.le_sup (f := fun j : Fin (r + 1) => D - j.1 + b j)
              (Finset.mem_filter.mpr ⟨mem_univ _, by omega⟩)
          have hbound : m.1 - jc.1.1 + jc.2.1 < h := by
            have := jc.2.2
            by_cases hq_clamp : q ≤ (univ.filter fun j : Fin (r + 1) => j.1 ≤ D).sup fun j => D - j.1 + b j
            · have hh_eq : h = q := Nat.min_eq_left hq_clamp
              have := a.2; omega
            · have hh_eq : h = (univ.filter fun j : Fin (r + 1) => j.1 ≤ D).sup fun j => D - j.1 + b j :=
                Nat.min_eq_right (le_of_not_ge hq_clamp)
              omega
          have hT0 : T' a m c = 0 := by
            rw [hc_eq]; exact jet_vandermonde_zero_above hα b hb hh_le m jc.1 jc.2 hbound a ha_ge
          rw [hT0, zero_mul]
      · rw [hw _ fun ⟨h1, _⟩ => hI h1, mul_zero]
    · rw [hw _ fun ⟨_, h2⟩ => hmD h2, mul_zero]
  let fRes : U →ₗ[ℂ] Y :=
    { toFun := fun w => ⟨(koszulFlat p T').mulVecLin w.1, hmaps' w.1 w.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  have hker_le : Module.finrank ℂ (LinearMap.ker fRes) ≤
      Module.finrank ℂ (LinearMap.ker (koszulFlat p T').mulVecLin) := by
    let incl : LinearMap.ker fRes →ₗ[ℂ] LinearMap.ker (koszulFlat p T').mulVecLin :=
      { toFun := fun ⟨⟨w, _⟩, hw⟩ => ⟨w, congrArg Subtype.val hw⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact LinearMap.finrank_le_finrank_of_injective (f := incl) fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ heq =>
      Subtype.ext (Subtype.ext (show _ = _ from congrArg (fun z => z.1) heq))
  let eU : U ≃ₗ[ℂ] (domIdx → ℂ) :=
    { toFun := fun w x => w.1 x.1
      invFun := fun g => ⟨fun x => if hx : (∀ i ∈ x.1.1, i.1 < h) ∧ x.2.1 ≤ D then g ⟨x, hx⟩ else 0,
        fun x hx => by simp [hx]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun w => Subtype.ext (funext fun x => by
        by_cases hx : (∀ i ∈ x.1.1, i.1 < h) ∧ x.2.1 ≤ D
        · dsimp only; exact dif_pos hx
        · dsimp only; rw [dif_neg hx, w.2 x hx])
      right_inv := fun g => funext fun ⟨x, hx⟩ => by dsimp only; exact dif_pos hx }
  let eY : Y ≃ₗ[ℂ] (codIdx → ℂ) :=
    { toFun := fun y z => y.1 z.1
      invFun := fun g => ⟨fun z => if hz : (∀ i ∈ z.1.1, i.1 < h) ∧ ((sigmaFinEquiv b hb).symm z.2).1.1 ≤ D
        then g ⟨z, hz⟩ else 0, fun z hz => by simp [hz]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun y => Subtype.ext (funext fun z => by
        by_cases hz : (∀ i ∈ z.1.1, i.1 < h) ∧ ((sigmaFinEquiv b hb).symm z.2).1.1 ≤ D
        · dsimp only; exact dif_pos hz
        · dsimp only; rw [dif_neg hz, y.2 z hz])
      right_inv := fun g => funext fun ⟨z, hz⟩ => by dsimp only; exact dif_pos hz }
  have hsub_card : ∀ k : ℕ, Fintype.card {S : SubFin q k // ∀ i ∈ S.1, i.1 < h} = Nat.choose h k := by
    intro k
    let Hset : Finset (Fin q) := univ.filter fun i : Fin q => i.1 < h
    have hHcard : Hset.card = h := by
      have : Hset = (Finset.range h).attach.image fun t => ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩ := by
        ext i; simp only [Hset, mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_range]
        exact ⟨fun hi => ⟨i.1, hi, Fin.ext rfl⟩, fun ⟨t, ht, he⟩ => he ▸ ht⟩
      rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    let e : {S : SubFin q k // ∀ i ∈ S.1, i.1 < h} ≃ Finset.powersetCard k Hset :=
      { toFun := fun S => ⟨S.1.1, Finset.mem_powersetCard.mpr
          ⟨fun i hi => Finset.mem_filter.mpr ⟨mem_univ _, S.2 i hi⟩, S.1.2⟩⟩
        invFun := fun T => ⟨⟨T.1, (Finset.mem_powersetCard.mp T.2).2⟩,
          fun i hi => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp T.2).1 hi)).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, hHcard]
  have hU_dim : Module.finrank ℂ U = Nat.choose h p * (D + 1) := by
    rw [LinearEquiv.finrank_eq eU, Module.finrank_pi]
    let eD : domIdx ≃ {S : SubFin q p // ∀ i ∈ S.1, i.1 < h} × {m : Fin n // m.1 ≤ D} :=
      { toFun := fun ⟨⟨S, m⟩, h1, h2⟩ => (⟨S, h1⟩, ⟨m, h2⟩)
        invFun := fun (⟨S, h1⟩, ⟨m, h2⟩) => ⟨(S, m), h1, h2⟩
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eD, Fintype.card_prod, hsub_card p]
    congr 1
    let eM : {m : Fin n // m.1 ≤ D} ≃ Fin (D + 1) :=
      { toFun := fun m => ⟨m.1.1, Nat.lt_succ_of_le m.2⟩
        invFun := fun t => ⟨⟨t.1, by have := t.2; omega⟩, Nat.le_of_lt_succ t.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eM, Fintype.card_fin]
  have hY_dim : Module.finrank ℂ Y =
      Nat.choose h (p + 1) * ∑ j ∈ univ.filter (fun j : Fin (r + 1) => j.1 ≤ D), b j := by
    rw [LinearEquiv.finrank_eq eY, Module.finrank_pi]
    let eC : codIdx ≃ {S : SubFin q (p + 1) // ∀ i ∈ S.1, i.1 < h} ×
        (Σ j : {j : Fin (r + 1) // j.1 ≤ D}, Fin (b j.1)) :=
      { toFun := fun ⟨⟨S, c⟩, h1, h2⟩ =>
          (⟨S, h1⟩, ⟨⟨((sigmaFinEquiv b hb).symm c).1, h2⟩, ((sigmaFinEquiv b hb).symm c).2⟩)
        invFun := fun (⟨S, h1⟩, ⟨⟨j, hj⟩, k⟩) =>
          ⟨(S, sigmaFinEquiv b hb ⟨j, k⟩), h1, by simpa using hj⟩
        left_inv := fun ⟨⟨S, c⟩, _, _⟩ => by simp
        right_inv := fun (⟨S, _⟩, ⟨⟨j, _⟩, k⟩) => by
          refine Prod.ext rfl (Sigma.ext (Subtype.ext (by simp)) ?_)
          have h := (sigmaFinEquiv b hb).symm_apply_apply ⟨j, k⟩
          have : ∀ (x y : Σ t : Fin (r + 1), Fin (b t)), x = y → x.2 ≍ y.2 := by
            rintro _ _ rfl; rfl
          exact this _ _ h }
    rw [Fintype.card_congr eC, Fintype.card_prod, hsub_card (p + 1)]
    congr 1
    simp only [Fintype.card_sigma, Fintype.card_fin]
    rw [← Finset.sum_coe_sort (univ.filter fun j : Fin (r + 1) => j.1 ≤ D)]
    let eJ : {j : Fin (r + 1) // j.1 ≤ D} ≃ univ.filter (fun j : Fin (r + 1) => j.1 ≤ D) :=
      Equiv.subtypeEquivRight fun _ => by simp
    exact Fintype.sum_equiv eJ _ _ fun _ => rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker fRes
  have hr_le : Module.finrank ℂ (LinearMap.range fRes) ≤ Module.finrank ℂ Y := Submodule.finrank_le _
  have hrnZ : (Module.finrank ℂ (LinearMap.range fRes) : ℤ) +
      (Module.finrank ℂ (LinearMap.ker fRes) : ℤ) = (Nat.choose h p : ℤ) * ((D : ℤ) + 1) := by
    rw [hU_dim] at hrn; exact_mod_cast hrn
  have hrleZ : (Module.finrank ℂ (LinearMap.range fRes) : ℤ) ≤
      (Nat.choose h (p + 1) : ℤ) * (∑ j ∈ univ.filter (fun j : Fin (r + 1) => j.1 ≤ D), b j : ℤ) := by
    rw [hY_dim] at hr_le; exact_mod_cast hr_le
  have hkleZ : (Module.finrank ℂ (LinearMap.ker fRes) : ℤ) ≤
      (Module.finrank ℂ (LinearMap.ker (koszulFlat p T').mulVecLin) : ℤ) := by
    exact_mod_cast hker_le
  change (Nat.choose h p * (D + 1) : ℤ) -
      (Nat.choose h (p + 1) * ∑ j ∈ univ.filter (fun j : Fin (r + 1) => j.1 ≤ D), b j : ℤ) ≤
    (Module.finrank ℂ (LinearMap.ker (koszulFlat p T').mulVecLin) : ℤ)
  omega

/-- **Theorem 3.3(3a) (Leibniz derivative formula for nodal factorization).** -/
theorem theorem_3_3_part3_leibniz {q : ℕ} (α : Fin q → ℂ) (J : Finset (Fin q))
    {a : Fin q} (ha : a ∈ J) (g : ℂ[X]) {j : ℕ} (_hj : 1 ≤ j) :
    (Polynomial.derivative^[j] (omegaPoly α (J.erase a)ᶜ * g)).eval (α a) =
      (j : ℂ) * (Polynomial.derivative^[j - 1] (omegaPoly α Jᶜ * g)).eval (α a) := by
  have hcompl : (J.erase a)ᶜ = insert a Jᶜ := by ext x; simp [Finset.mem_compl]
  have hnot : a ∉ Jᶜ := by simp [ha]
  have hfac : omegaPoly α (J.erase a)ᶜ * g =
      (Polynomial.X - Polynomial.C (α a)) * (omegaPoly α Jᶜ * g) := by
    rw [hcompl, omegaPoly, Finset.prod_insert hnot]; simp [omegaPoly, mul_assoc]
  rw [hfac, leibniz_linear_factor, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, zero_add,
    Polynomial.eval_smul, smul_eq_mul]

/-- **Theorem 3.3(3b) (Nodal factorization when `b_0 = p + 1`).** -/
theorem theorem_3_3_part3_factor {p r n : ℕ} {α : Fin (2 * p + 1) → ℂ}
    (hα : Function.Injective α) (b : Fin (r + 1) → ℕ) (hb : ∑ i, b i = n)
    (hb0 : b 0 = p + 1) (w : SubFin (2 * p + 1) p × Fin n → ℂ) :
    (koszulFlat p (jetTensor (2 * p + 1) r n α b hb)).mulVec w = 0 ↔
      ∃! g : SubFin (2 * p + 1) p → ℂ[X],
        (∀ I, g I ∈ Polynomial.degreeLT ℂ (n - (p + 1))) ∧
        (∀ I, polyOfVec (fun m => w (I, m)) = omegaPoly α I.1ᶜ * g I) ∧
        (∀ (J : SubFin (2 * p + 1) (p + 1)) (j : Fin (r + 1)) (k : Fin (b j)), 1 ≤ j.1 →
          ∑ a : {x : Fin (2 * p + 1) // x ∈ J.1},
            kSign J.1 a.1 * (j.1 : ℂ) *
              (Polynomial.derivative^[j.1 - 1]
                (omegaPoly α J.1ᶜ * g ⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩)).eval (α a.1) *
              (α a.1) ^ k.1 = 0) := by
  classical
  let q := 2 * p + 1
  have huniq_g : ∀ (I : SubFin q p) (g₁ g₂ : ℂ[X]),
      omegaPoly α I.1ᶜ * g₁ = omegaPoly α I.1ᶜ * g₂ → g₁ = g₂ :=
    fun I _ _ heq => mul_left_cancel₀ (omegaPoly_ne_zero α I.1ᶜ) heq
  have hdeg_g : ∀ (I : SubFin q p) (g : ℂ[X]),
      omegaPoly α I.1ᶜ * g ∈ Polynomial.degreeLT ℂ n → g ∈ Polynomial.degreeLT ℂ (n - (p + 1)) := by
    intro I g hmem
    apply mem_degreeLT_of_natDegree_lt
    by_cases hg : g = 0
    · exact Or.inl hg
    · right
      have hcard : I.1ᶜ.card = p + 1 := by
        rw [Finset.card_compl, Fintype.card_fin, I.2]; omega
      have hmul_ne : omegaPoly α I.1ᶜ * g ≠ 0 := mul_ne_zero (omegaPoly_ne_zero α I.1ᶜ) hg
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hmul_ne] at hmem
      have hlt : (omegaPoly α I.1ᶜ * g).natDegree < n := by exact_mod_cast hmem
      rw [Polynomial.natDegree_mul (omegaPoly_ne_zero α I.1ᶜ) hg, omegaPoly_natDegree, hcard] at hlt
      omega
  constructor
  · intro hw
    -- Step 1: `j = 0` rows force `f_I(α_a) = 0` for all `a ∉ I`.
    have hvanish : ∀ (I : SubFin q p) (a : Fin q), a ∉ I.1 →
        (polyOfVec (fun m => w (I, m))).eval (α a) = 0 := by
      intro I a ha
      let J : SubFin q (p + 1) := ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩
      let emb := J.1.orderEmbOfFin J.2
      have hv := vandermonde_col_inj' (fun s : Fin (p + 1) => α (emb s))
        (fun s₁ s₂ h => emb.injective (hα h))
        (fun s => kSign J.1 (emb s) *
          (polyOfVec (fun m => w (⟨J.1.erase (emb s),
            by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 s), J.2]; omega⟩, m))).eval (α (emb s)))
        (fun k => by
          have hk0 : k.1 < b 0 := by omega
          have hr := congrFun hw (J, sigmaFinEquiv b hb ⟨0, ⟨k.1, hk0⟩⟩)
          rw [Pi.zero_apply, jet_mulVec_sigma] at hr
          let eJ : Fin (p + 1) ≃ {x : Fin q // x ∈ J.1} :=
            Equiv.ofBijective (fun s => ⟨emb s, Finset.orderEmbOfFin_mem J.1 J.2 s⟩)
              ⟨fun s₁ s₂ h => emb.injective (congrArg Subtype.val h),
               fun ⟨x, hx⟩ => by
                 have hm : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
                 obtain ⟨s, rfl⟩ := hm; exact ⟨s, rfl⟩⟩
          rw [← Fintype.sum_equiv eJ _ _ fun _ => rfl] at hr
          rw [← hr]
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp only [eJ, Equiv.ofBijective_apply, Fin.val_zero, Function.iterate_zero, id_eq]
          ring)
      have hmem : a ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self a I.1
      obtain ⟨s₀, hs₀⟩ := hmem
      have hs := congrFun hv s₀
      have hks : kSign J.1 (emb s₀) ≠ 0 := by simp [kSign]
      have h0 := (mul_eq_zero.mp hs).resolve_left hks
      have hIeq : (⟨J.1.erase (emb s₀),
          by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 s₀), J.2]; omega⟩ : SubFin q p) = I :=
        Subtype.ext (by change (insert a I.1).erase (emb s₀) = I.1; rw [hs₀, Finset.erase_insert ha])
      rwa [hIeq, hs₀] at h0
    have hex_g : ∀ I : SubFin q p, ∃ g : ℂ[X], polyOfVec (fun m => w (I, m)) = omegaPoly α I.1ᶜ * g :=
      fun I => (omegaPoly_dvd_iff_roots hα I.1ᶜ _).mpr fun a ha => hvanish I a (Finset.mem_compl.mp ha)
    choose g hg using hex_g
    refine ⟨g, ⟨fun I => hdeg_g I (g I) (hg I ▸ polyOfVec_mem_degreeLT _), hg, ?_⟩, ?_⟩
    · intro J j k hj
      have hr := congrFun hw (J, sigmaFinEquiv b hb ⟨j, k⟩)
      rw [Pi.zero_apply, jet_mulVec_sigma] at hr
      rw [← hr]
      refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ => ?_
      rw [hg, theorem_3_3_part3_leibniz α J.1 ha _ hj]; ring
    · intro g' ⟨_, hg', _⟩
      funext I; exact huniq_g I (g' I) (g I) ((hg' I).symm.trans (hg I))
  · rintro ⟨g, ⟨_, hg, hsys⟩, _⟩
    funext ⟨J, c⟩
    let jc := (sigmaFinEquiv b hb).symm c
    have hc_eq : c = sigmaFinEquiv b hb jc := ((sigmaFinEquiv b hb).apply_symm_apply c).symm
    rw [Pi.zero_apply, hc_eq, jet_mulVec_sigma]
    by_cases hj : jc.1.1 = 0
    · rcases jc with ⟨j, k⟩
      dsimp only at hj
      have hj0 : j = 0 := Fin.ext hj
      subst hj0
      refine Finset.sum_eq_zero fun ⟨a, ha⟩ _ => ?_
      rw [show ((sigmaFinEquiv b hb).symm c) = ⟨0, k⟩ by rw [hc_eq, Equiv.symm_apply_apply]]
      dsimp only
      rw [Fin.val_zero, Function.iterate_zero, id_eq, hg]
      have hroot : (omegaPoly α (J.1.erase a)ᶜ).eval (α a) = 0 := by
        rw [omegaPoly_eval]
        exact Finset.prod_eq_zero (Finset.mem_compl.mpr (Finset.notMem_erase a J.1)) (sub_self _)
      rw [Polynomial.eval_mul, hroot, zero_mul, mul_zero, zero_mul]
    · have hj1 : 1 ≤ jc.1.1 := by omega
      have h := hsys J jc.1 jc.2 hj1
      rw [← h]
      refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ => ?_
      rw [hg, theorem_3_3_part3_leibniz α J.1 ha _ hj1]; ring

/-- Shift matrix `L_j(c)` (unit lower triangular, `L_j(c) v_{b_j}(t) = v_{b_j}(t + c)`). -/
private def shiftL (m : ℕ) (c : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun k₁ k₂ => if k₂.1 ≤ k₁.1 then (Nat.choose k₁.1 k₂.1 : ℂ) * c ^ (k₁.1 - k₂.1) else 0

/-- Shift matrix `T(c)` (unit upper triangular, `(T(c) f)(t) = f(t + c)`). -/
private def shiftT (n : ℕ) (c : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun m₁ m₂ => if m₁.1 ≤ m₂.1 then (Nat.choose m₂.1 m₁.1 : ℂ) * c ^ (m₂.1 - m₁.1) else 0

private lemma shiftL_det (m : ℕ) (c : ℂ) : (shiftL m c).det = 1 := by
  have htri : (shiftL m c).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i.1 < j.1 := hij
    simp only [shiftL, if_neg (by omega : ¬ j.1 ≤ i.1)]
  rw [htri.det]
  refine Finset.prod_eq_one fun i _ => ?_
  have hsq : ∀ (x : (Fin m)ᵒᵈ), (Matrix.toSquareBlock (shiftL m c) OrderDual.toDual x).det = 1 := by
    intro x
    have h1 : ∀ (u v : {a : Fin m // OrderDual.toDual a = x}),
        Matrix.toSquareBlock (shiftL m c) OrderDual.toDual x u v = 1 := by
      intro ⟨u, hu⟩ ⟨v, hv⟩
      have huv : u = v := hu.trans hv.symm
      subst huv; simp [Matrix.toSquareBlock_def, shiftL]
    haveI : Unique {a : Fin m // OrderDual.toDual a = x} :=
      ⟨⟨⟨OrderDual.ofDual x, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
    rw [Matrix.det_unique]; exact h1 default default
  exact hsq i

private lemma shiftT_det (n : ℕ) (c : ℂ) : (shiftT n c).det = 1 := by
  have htri : (shiftT n c).BlockTriangular id := by
    intro i j hij
    have hlt : j.1 < i.1 := hij
    simp only [shiftT, if_neg (by omega : ¬ i.1 ≤ j.1)]
  rw [htri.det]
  refine Finset.prod_eq_one fun i _ => ?_
  haveI : Unique {a : Fin n // id a = i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
  rw [Matrix.det_unique]
  change shiftT n c (default : {a : Fin n // id a = i}).1 (default : {a : Fin n // id a = i}).1 = 1
  simp [shiftT]

private lemma deriv_iter_comp_add (P : ℂ[X]) (c : ℂ) (j : ℕ) :
    Polynomial.derivative^[j] (P.comp (Polynomial.X + Polynomial.C c)) =
      (Polynomial.derivative^[j] P).comp (Polynomial.X + Polynomial.C c) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_comp,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
      add_zero, one_mul, Function.iterate_succ_apply']

/-- **Theorem 3.3(3c) (Matrix factorization for node-translation invariance).** -/
theorem theorem_3_3_part3_shift {q r n : ℕ} (α : Fin q → ℂ) (b : Fin (r + 1) → ℕ)
    (hb : ∑ i, b i = n) (p : ℕ) (c : ℂ) :
    ∃ (Lblk : Matrix (SubFin q (p + 1) × Fin n) (SubFin q (p + 1) × Fin n) ℂ)
      (Tblk : Matrix (SubFin q p × Fin n) (SubFin q p × Fin n) ℂ),
      Lblk.det = 1 ∧ Tblk.det = 1 ∧
      koszulFlat p (jetTensor q r n (fun a => α a + c) b hb) =
        Lblk * koszulFlat p (jetTensor q r n α b hb) * Tblk := by
  classical
  let eB := sigmaFinEquiv b hb
  let Lmat : Matrix (Fin n) (Fin n) ℂ := fun c₁ c₂ =>
    let j₁ := eB.symm c₁; let j₂ := eB.symm c₂
    if h : j₁.1 = j₂.1 then shiftL (b j₁.1) c j₁.2 (h ▸ j₂.2) else 0
  let Lblk : Matrix (SubFin q (p + 1) × Fin n) (SubFin q (p + 1) × Fin n) ℂ :=
    fun ⟨J₁, c₁⟩ ⟨J₂, c₂⟩ => if J₁ = J₂ then Lmat c₁ c₂ else 0
  let Tblk : Matrix (SubFin q p × Fin n) (SubFin q p × Fin n) ℂ :=
    fun ⟨I₁, m₁⟩ ⟨I₂, m₂⟩ => if I₁ = I₂ then shiftT n c m₁ m₂ else 0
  have hLmat_det : Lmat.det = 1 := by
    have htri : Lmat.BlockTriangular OrderDual.toDual := by
      intro c₁ c₂ hlt
      have hlt' : c₁.1 < c₂.1 := hlt
      simp only [Lmat]
      split_ifs with hj
      · have hk_lt : (eB.symm c₁).2.1 < (hj ▸ (eB.symm c₂).2).1 := by
          have h1 : blockOffset b (eB.symm c₁).1 + (eB.symm c₁).2.1 = c₁.1 :=
            congrArg Fin.val (eB.apply_symm_apply c₁)
          have h2 : blockOffset b (eB.symm c₂).1 + (eB.symm c₂).2.1 = c₂.1 :=
            congrArg Fin.val (eB.apply_symm_apply c₂)
          have haux : ∀ (j₁ j₂ : Fin (r + 1)) (k₁ : Fin (b j₁)) (k₂ : Fin (b j₂)) (h : j₁ = j₂),
              blockOffset b j₁ + k₁.1 < blockOffset b j₂ + k₂.1 →
              k₁.1 < (h ▸ k₂).1 := by
            rintro j₁ _ k₁ k₂ rfl hlt0; dsimp only; omega
          exact haux (eB.symm c₁).1 (eB.symm c₂).1 (eB.symm c₁).2 (eB.symm c₂).2 hj (by omega)
        dsimp only [shiftL]
        exact if_neg (by omega)
      · rfl
    rw [htri.det]
    refine Finset.prod_eq_one fun i _ => ?_
    haveI : Unique {a : Fin n // OrderDual.toDual a = i} :=
      ⟨⟨⟨OrderDual.ofDual i, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
    rw [Matrix.det_unique]
    change Lmat (default : {a : Fin n // OrderDual.toDual a = i}).1 (default : {a : Fin n // OrderDual.toDual a = i}).1 = 1
    simp [Lmat, shiftL]
  have hLblk_det : Lblk.det = 1 := by
    -- Use `reindex` to `(Fin n × SubFin q (p+1))` to apply `det_blockDiagonal`.
    let eSwap : SubFin q (p + 1) × Fin n ≃ Fin n × SubFin q (p + 1) := Equiv.prodComm _ _
    rw [← Matrix.det_reindex_self eSwap Lblk]
    have hbd : Lblk.reindex eSwap eSwap = Matrix.blockDiagonal (fun _ : SubFin q (p + 1) => Lmat) := by
      ext ⟨c₁, J₁⟩ ⟨c₂, J₂⟩
      simp [Lblk, eSwap, Matrix.blockDiagonal_apply]
    rw [hbd, Matrix.det_blockDiagonal]
    exact Finset.prod_eq_one fun _ _ => hLmat_det
  have hTblk_det : Tblk.det = 1 := by
    let eSwap : SubFin q p × Fin n ≃ Fin n × SubFin q p := Equiv.prodComm _ _
    rw [← Matrix.det_reindex_self eSwap Tblk]
    have hbd : Tblk.reindex eSwap eSwap = Matrix.blockDiagonal (fun _ : SubFin q p => shiftT n c) := by
      ext ⟨m₁, I₁⟩ ⟨m₂, I₂⟩
      simp [Tblk, eSwap, Matrix.blockDiagonal_apply]
    rw [hbd, Matrix.det_blockDiagonal]
    exact Finset.prod_eq_one fun _ _ => shiftT_det n c
  refine ⟨Lblk, Tblk, hLblk_det, hTblk_det, ?_⟩
  ext ⟨J, c₁⟩ ⟨I, m₂⟩
  simp only [Matrix.mul_apply, Lblk, Tblk]
  have hsimp : (∑ x : SubFin q (p + 1) × Fin n, ∑ y : SubFin q p × Fin n,
        (if J = x.1 then Lmat c₁ x.2 else 0) * koszulFlat p (jetTensor q r n α b hb) x y *
          (if y.1 = I then shiftT n c y.2 m₂ else 0)) =
      ∑ c₂ : Fin n, ∑ m₁ : Fin n,
        Lmat c₁ c₂ * koszulFlat p (jetTensor q r n α b hb) (J, c₂) (I, m₁) * shiftT n c m₁ m₂ := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single J (fun J' _ hne => by simp [hne.symm]) (fun h => absurd (mem_univ J) h)]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single I (fun I' _ hne => by simp [hne]) (fun h => absurd (mem_univ I) h)]
    simp
  simp only [Finset.sum_mul]
  have hrew : (∑ y : SubFin q p × Fin n, (∑ x : SubFin q (p + 1) × Fin n,
      (if J = x.1 then Lmat c₁ x.2 else 0) * koszulFlat p (jetTensor q r n α b hb) x y) *
        (if y.1 = I then shiftT n c y.2 m₂ else 0)) =
      ∑ x : SubFin q (p + 1) × Fin n, ∑ y : SubFin q p × Fin n,
        (if J = x.1 then Lmat c₁ x.2 else 0) * koszulFlat p (jetTensor q r n α b hb) x y *
          (if y.1 = I then shiftT n c y.2 m₂ else 0) := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  have hgoal_rew : (∑ y : SubFin q p × Fin n, ∑ x : SubFin q (p + 1) × Fin n,
      (if J = x.1 then Lmat c₁ x.2 else 0) * koszulFlat p (jetTensor q r n α b hb) x y *
        (if y.1 = I then shiftT n c y.2 m₂ else 0)) =
      ∑ x : SubFin q (p + 1) × Fin n, ∑ y : SubFin q p × Fin n,
        (if J = x.1 then Lmat c₁ x.2 else 0) * koszulFlat p (jetTensor q r n α b hb) x y *
          (if y.1 = I then shiftT n c y.2 m₂ else 0) := Finset.sum_comm
  rw [hgoal_rew, hsimp]
  -- Entrywise identity on each `a : Fin q`.
  have hslice : ∀ (a : Fin q),
      jetTensor q r n (fun x => α x + c) b hb a m₂ c₁ =
        ∑ c₂ : Fin n, ∑ m₁ : Fin n,
          Lmat c₁ c₂ * jetTensor q r n α b hb a m₁ c₂ * shiftT n c m₁ m₂ := by
    intro a
    rcases eB.surjective c₁ with ⟨⟨j, k₁⟩, rfl⟩
    have hLsum : ∑ c₂ : Fin n, ∑ m₁ : Fin n,
          Lmat (eB ⟨j, k₁⟩) c₂ * jetTensor q r n α b hb a m₁ c₂ * shiftT n c m₁ m₂ =
        (∑ k₂ : Fin (b j), shiftL (b j) c k₁ k₂ * (α a) ^ k₂.1) *
          (∑ m₁ : Fin n, (Polynomial.derivative^[j.1] (Polynomial.X ^ m₁.1)).eval (α a) *
            shiftT n c m₁ m₂) := by
      rw [← Fintype.sum_equiv eB _ _ fun _ => rfl, Fintype.sum_sigma]
      rw [Finset.sum_eq_single j]
      · simp only [Lmat, Equiv.symm_apply_apply, ↓reduceDIte]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        have hk2 : jetTensor q r n α b hb a m₁ (eB ⟨j, k₂⟩) =
            (Polynomial.derivative^[j.1] (Polynomial.X ^ m₁.1)).eval (α a) * (α a) ^ k₂.1 :=
          jetTensor_apply_sigma α b hb a m₁ j k₂
        have hL1 : shiftL (b (eB.symm (eB ⟨j, k₁⟩)).1) c (eB.symm (eB ⟨j, k₁⟩)).2
            ((by simp only [Equiv.symm_apply_apply] : (eB.symm (eB ⟨j, k₁⟩)).1 = (eB.symm (eB ⟨j, k₂⟩)).1) ▸ (eB.symm (eB ⟨j, k₂⟩)).2) =
            shiftL (b j) c k₁ k₂ := by
          have hs1 := eB.symm_apply_apply ⟨j, k₁⟩
          have hs2 := eB.symm_apply_apply ⟨j, k₂⟩
          have hgen : ∀ (x y : Σ t : Fin (r + 1), Fin (b t)) (hx : x = ⟨j, k₁⟩) (hy : y = ⟨j, k₂⟩)
              (hxy : x.1 = y.1), shiftL (b x.1) c x.2 (hxy ▸ y.2) = shiftL (b j) c k₁ k₂ := by
            rintro _ _ rfl rfl _; rfl
          exact hgen _ _ hs1 hs2 (by rw [hs1, hs2])
        rw [hk2, hL1]; ring
      · intro j' _ hne
        exact Finset.sum_eq_zero fun k₂ _ => Finset.sum_eq_zero fun m₁ _ => by
          simp [Lmat, hne.symm]
      · intro h; exact absurd (mem_univ j) h
    have hpow : ∑ k₂ : Fin (b j), shiftL (b j) c k₁ k₂ * (α a) ^ k₂.1 = (α a + c) ^ k₁.1 := by
      rw [add_pow]
      have hfin : (∑ k₂ ∈ Finset.range (k₁.1 + 1), (α a) ^ k₂ * c ^ (k₁.1 - k₂) * (Nat.choose k₁.1 k₂ : ℂ)) =
          ∑ k₂ : Fin (b j), shiftL (b j) c k₁ k₂ * (α a) ^ k₂.1 := by
        symm
        calc ∑ k₂ : Fin (b j), shiftL (b j) c k₁ k₂ * (α a) ^ k₂.1
            = ∑ k₂ : Fin (b j), if k₂.1 < k₁.1 + 1 then
                (α a) ^ k₂.1 * c ^ (k₁.1 - k₂.1) * (Nat.choose k₁.1 k₂.1 : ℂ) else 0 :=
              Finset.sum_congr rfl fun k₂ _ => by
                simp only [shiftL]
                split_ifs with h1 h2
                · ring
                · omega
                · omega
                · simp
          _ = ∑ t ∈ Finset.range (k₁.1 + 1), (α a) ^ t * c ^ (k₁.1 - t) * (Nat.choose k₁.1 t : ℂ) := by
              have hle : k₁.1 + 1 ≤ b j := k₁.2
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun k₂ _ => k₂.1) ?_ ?_ ?_ ?_
              · intro k₂ hk₂; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk₂).2
              · intro k₂ _ k₂' _ he; exact Fin.ext he
              · intro t ht
                exact ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
                  Finset.mem_filter.mpr ⟨mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩
              · intro _ _; rfl
      exact hfin.symm
    have hder : ∑ m₁ : Fin n, (Polynomial.derivative^[j.1] (Polynomial.X ^ m₁.1)).eval (α a) *
          shiftT n c m₁ m₂ =
        (Polynomial.derivative^[j.1] (Polynomial.X ^ m₂.1)).eval (α a + c) := by
      have hpoly : (Polynomial.X + Polynomial.C c : ℂ[X]) ^ m₂.1 =
          ∑ m₁ : Fin n, Polynomial.C (shiftT n c m₁ m₂) * Polynomial.X ^ m₁.1 := by
        rw [add_pow]
        have hle : m₂.1 + 1 ≤ n := m₂.2
        symm
        calc ∑ m₁ : Fin n, Polynomial.C (shiftT n c m₁ m₂) * Polynomial.X ^ m₁.1
            = ∑ m₁ : Fin n, if m₁.1 < m₂.1 + 1 then
                Polynomial.X ^ m₁.1 * Polynomial.C c ^ (m₂.1 - m₁.1) * (Nat.choose m₂.1 m₁.1 : ℂ[X])
              else 0 := Finset.sum_congr rfl fun m₁ _ => by
                simp only [shiftT]
                split_ifs with h1 h2
                · simp [map_mul, map_pow, map_natCast]; ring
                · omega
                · omega
                · simp
          _ = ∑ t ∈ Finset.range (m₂.1 + 1),
                Polynomial.X ^ t * Polynomial.C c ^ (m₂.1 - t) * (Nat.choose m₂.1 t : ℂ[X]) := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun m₁ _ => m₁.1) ?_ ?_ ?_ ?_
              · intro m₁ hm₁; exact Finset.mem_range.mpr (Finset.mem_filter.mp hm₁).2
              · intro m₁ _ m₁' _ he; exact Fin.ext he
              · intro t ht
                exact ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
                  Finset.mem_filter.mpr ⟨mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩
              · intro _ _; rfl
      have hlhs : (Polynomial.derivative^[j.1] ((Polynomial.X + Polynomial.C c : ℂ[X]) ^ m₂.1)).eval (α a) =
          (Polynomial.derivative^[j.1] (Polynomial.X ^ m₂.1)).eval (α a + c) := by
        have hcomp : (Polynomial.X ^ m₂.1 : ℂ[X]).comp (Polynomial.X + Polynomial.C c) =
            (Polynomial.X + Polynomial.C c) ^ m₂.1 := by simp
        rw [← hcomp, deriv_iter_comp_add, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C]
      rw [← hlhs, hpoly]
      have := polyOfVec_deriv_eval (fun m₁ : Fin n => shiftT n c m₁ m₂) j.1 (α a)
      simpa [polyOfVec] using this.symm
    rw [hLsum, hpow, hder, jetTensor_apply_sigma, mul_comm]
  simp only [koszulFlat, hslice]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => arg 2; ext c₂; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hcond : a ∉ I.1 ∧ insert a I.1 = J.1
  · simp only [if_pos hcond]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun m₁ _ => by ring
  · simp [hcond]

/-- **Theorem 3.3(3d) (Exact determinant invariance under node shift).** -/
theorem theorem_3_3_part3_det_shift {p r n : ℕ} (α : Fin (2 * p + 1) → ℂ)
    (b : Fin (r + 1) → ℕ) (hb : ∑ i, b i = n) (c : ℂ) :
    let e : SubFin (2 * p + 1) (p + 1) × Fin n ≃ SubFin (2 * p + 1) p × Fin n :=
      Equiv.prodCongr
        { toFun := fun J => ⟨J.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, J.2]; omega⟩
          invFun := fun I => ⟨I.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega⟩
          left_inv := fun J => Subtype.ext (compl_compl J.1)
          right_inv := fun I => Subtype.ext (compl_compl I.1) }
        (Equiv.refl _)
    ((koszulFlat p (jetTensor (2 * p + 1) r n (fun a => α a + c) b hb)).submatrix e.symm id).det =
      ((koszulFlat p (jetTensor (2 * p + 1) r n α b hb)).submatrix e.symm id).det := by
  intro e
  obtain ⟨Lblk, Tblk, hL, hT, hfac⟩ := theorem_3_3_part3_shift α b hb p c
  have hsub : (koszulFlat p (jetTensor (2 * p + 1) r n (fun a => α a + c) b hb)).submatrix e.symm id =
      (Lblk.submatrix e.symm e.symm) *
        ((koszulFlat p (jetTensor (2 * p + 1) r n α b hb)).submatrix e.symm id) * Tblk := by
    ext u v
    simp only [hfac, Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
    rw [show (∑ w : SubFin (2 * p + 1) p × Fin n,
        (∑ x : SubFin (2 * p + 1) (p + 1) × Fin n,
          Lblk (e.symm u) x * koszulFlat p (jetTensor (2 * p + 1) r n α b hb) x w) * Tblk w v) =
        ∑ w : SubFin (2 * p + 1) p × Fin n,
          (∑ x : SubFin (2 * p + 1) p × Fin n,
            Lblk (e.symm u) (e.symm x) * koszulFlat p (jetTensor (2 * p + 1) r n α b hb) (e.symm x) w) *
              Tblk w v from
      Finset.sum_congr rfl fun w _ =>
        congrArg (· * Tblk w v) (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm]
  have hdet_re : (Lblk.submatrix e.symm e.symm).det = Lblk.det := by
    have h := Matrix.det_reindex_self e Lblk
    rw [Matrix.reindex_apply] at h
    exact h
  rw [hsub, Matrix.det_mul, Matrix.det_mul, hdet_re, hL, hT, one_mul, mul_one]

/-- **Theorem 3.3(3e) (Kernel dimension invariance under node shift).** -/
lemma theorem_3_3_part3_ker_shift {p r n : ℕ} (α : Fin (2 * p + 1) → ℂ)
    (b : Fin (r + 1) → ℕ) (hb : ∑ i, b i = n) (c : ℂ) :
    Module.finrank ℂ (LinearMap.ker (koszulFlat p (jetTensor (2 * p + 1) r n (fun a => α a + c) b hb)).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (koszulFlat p (jetTensor (2 * p + 1) r n α b hb)).mulVecLin) := by
  obtain ⟨Lblk, Tblk, hL, hT, hfac⟩ := theorem_3_3_part3_shift α b hb p c
  set M₁ := koszulFlat p (jetTensor (2 * p + 1) r n (fun a => α a + c) b hb)
  set M₂ := koszulFlat p (jetTensor (2 * p + 1) r n α b hb)
  have hL_inv : Lblk⁻¹ * Lblk = 1 := Matrix.nonsing_inv_mul _ (by rw [hL]; exact isUnit_one)
  have hT_inv : Tblk * Tblk⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rw [hT]; exact isUnit_one)
  have hrk : M₁.rank = M₂.rank := by
    have h1 : M₁.rank ≤ M₂.rank := by
      rw [hfac]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have h2 : M₂.rank ≤ M₁.rank := by
      have hback : M₂ = Lblk⁻¹ * M₁ * Tblk⁻¹ := by
        rw [hfac, ← Matrix.mul_assoc Lblk⁻¹, ← Matrix.mul_assoc Lblk⁻¹, hL_inv,
          Matrix.one_mul, Matrix.mul_assoc, hT_inv, Matrix.mul_one]
      rw [hback]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    omega
  have hrn1 := LinearMap.finrank_range_add_finrank_ker M₁.mulVecLin
  have hrn2 := LinearMap.finrank_range_add_finrank_ker M₂.mulVecLin
  have hr1 : Module.finrank ℂ (LinearMap.range M₁.mulVecLin) = M₁.rank := rfl
  have hr2 : Module.finrank ℂ (LinearMap.range M₂.mulVecLin) = M₂.rank := rfl
  omega

/-- Smoothness helper: `t ↦ H(t) / ω(t)^m` is `C^∞` at any `a` where `ω(a) ≠ 0`. -/
private lemma contDiffAt_poly_div_pow (H Q : ℂ[X]) (m : ℕ) {a : ℂ} (hQ : Q.eval a ≠ 0) :
    ContDiffAt ℂ ⊤ (fun t : ℂ => H.eval t / Q.eval t ^ m) a := by
  have hHc : ContDiff ℂ ⊤ (fun t : ℂ => H.eval t) := contDiff_poly_eval H
  have hQc : ContDiff ℂ ⊤ (fun t : ℂ => Q.eval t ^ m) := (contDiff_poly_eval Q).pow m
  exact hHc.contDiffAt.div hQc.contDiffAt (pow_ne_zero m hQ)

private lemma iteratedDeriv_poly_eval (P : ℂ[X]) (j : ℕ) (a : ℂ) :
    iteratedDeriv j (fun t : ℂ => P.eval t) a = (Polynomial.derivative^[j] P).eval a := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv j (fun t : ℂ => P.eval t) =
      (fun t : ℂ => (Polynomial.derivative^[j] P).eval t) from funext ih]
    rw [Polynomial.deriv, Function.iterate_succ_apply']

/-- Algebraic partial-fraction residue theorem: if `deg H < |S|*(r+1) - 1`, then
`∑_{a ∈ S} (1 / r!) * iteratedDeriv r (H / ω_{S \ {a}}^{r+1}) (α a) = 0`. -/
private lemma algebraic_residue_sum_zero {q r : ℕ} {α : Fin q → ℂ} (hα : Function.Injective α)
    (S : Finset (Fin q)) (_hS : S.Nonempty) {H : ℂ[X]}
    (hH : H ∈ Polynomial.degreeLT ℂ (S.card * (r + 1) - 1)) :
    ∑ a ∈ S, ((r.factorial : ℂ)⁻¹ *
      iteratedDeriv r (fun t : ℂ => H.eval t / (omegaPoly α (S.erase a)).eval t ^ (r + 1)) (α a)) = 0 := by
  classical
  -- Construct Hermite partial-fraction decomposition `H = ∑_{a ∈ S} A_a * ω_{S \ {a}}^{r+1}` via CRT.
  let m := S.card * (r + 1)
  let evalMap : Polynomial.degreeLT ℂ m →ₗ[ℂ] (S → Fin (r + 1) → ℂ) :=
    { toFun := fun f a j => (Polynomial.derivative^[j.1] f.1).eval (α a.1)
      map_add' := fun f g => funext fun a => funext fun j => by
        change (Polynomial.derivative^[j.1] (f.1 + g.1)).eval (α a.1) = _
        rw [deriv_iter_add, Polynomial.eval_add]; rfl
      map_smul' := fun c f => funext fun a => funext fun j => by
        change (Polynomial.derivative^[j.1] (c • f.1)).eval (α a.1) = _
        rw [deriv_iter_smul, Polynomial.eval_smul]; rfl }
  have heval_inj : Function.Injective evalMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    have hroots : ∀ a ∈ S, ∀ j < r + 1, (Polynomial.derivative^[j] f.1).eval (α a) = 0 :=
      fun a ha j hj => congrFun (congrFun hf ⟨a, ha⟩) ⟨j, hj⟩
    have hdvd := (omegaPoly_pow_dvd_iff hα S (r + 1) f.1).mpr hroots
    apply Subtype.ext
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [Polynomial.natDegree_pow, omegaPoly_natDegree] at hle
    have hlt : f.1.natDegree < m := by
      have := Polynomial.mem_degreeLT.mp f.2
      rw [Polynomial.degree_eq_natDegree hne] at this; exact_mod_cast this
    dsimp only [m] at hlt; rw [mul_comm] at hle; omega
  have heval_bij : Function.Bijective evalMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [degreeLT_finrank, Module.finrank_pi_fintype]
      simp [m])).mp heval_inj |> fun hs => ⟨heval_inj, hs⟩
  -- Define `A` for all `a ∈ S` using the explicit formula and prove `H = ∑ A_a * ω_{S \ {a}}^{r+1}`.
  let A (a : Fin q) : ℂ[X] :=
    ∑ j : Fin (r + 1),
      Polynomial.C ((j.1.factorial : ℂ)⁻¹ *
        iteratedDeriv j.1 (fun t : ℂ => H.eval t / (omegaPoly α (S.erase a)).eval t ^ (r + 1)) (α a)) *
        (Polynomial.X - Polynomial.C (α a)) ^ j.1
  let RHS : ℂ[X] := ∑ a ∈ S, A a * omegaPoly α (S.erase a) ^ (r + 1)
  have hA_deg : ∀ a ∈ S, A a ∈ Polynomial.degreeLT ℂ (r + 1) := fun a _ =>
    Submodule.sum_mem _ fun j _ => mem_degreeLT_of_natDegree_lt (Or.inr <| by
      refine lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans ?_) j.2
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one])
  have hRHS_mem : RHS ∈ Polynomial.degreeLT ℂ m := by
    refine Submodule.sum_mem _ fun a ha => mem_degreeLT_of_natDegree_lt ?_
    by_cases hAa : A a = 0
    · left; simp [hAa]
    · right
      have hAlt : (A a).natDegree < r + 1 := by
        have := Polynomial.mem_degreeLT.mp (hA_deg a ha)
        rw [Polynomial.degree_eq_natDegree hAa] at this; exact_mod_cast this
      refine lt_of_le_of_lt (Polynomial.natDegree_mul_le (p := A a) (q := omegaPoly α (S.erase a) ^ (r + 1))) ?_
      rw [Polynomial.natDegree_pow, omegaPoly_natDegree, Finset.card_erase_of_mem ha, mul_comm]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
      change _ < S.card * (r + 1)
      have : S.card * (r + 1) = (S.card - 1) * (r + 1) + (r + 1) := by
        cases hSc : S.card with | zero => omega | succ k => simp [Nat.succ_mul]
      have hcomm1 : (S.card - 1) * (r + 1) = (r + 1) * (S.card - 1) := mul_comm _ _
      omega
  have hH_mem : H ∈ Polynomial.degreeLT ℂ m := by
    rw [Polynomial.mem_degreeLT]
    exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hH)
      (WithBot.coe_le_coe.mpr (Nat.sub_le (S.card * (r + 1)) 1))
  have heq_HR : H = RHS := by
    have hdiff : evalMap ⟨H - RHS, Submodule.sub_mem _ hH_mem hRHS_mem⟩ = 0 := by
      funext ⟨a, ha⟩ ⟨j, hj⟩
      change (Polynomial.derivative^[j] (H - RHS)).eval (α a) = 0
      have hsub_lin : ∀ t (P Q : ℂ[X]),
          Polynomial.derivative^[t] (P - Q) = Polynomial.derivative^[t] P - Polynomial.derivative^[t] Q := by
        intro t P Q; induction t with | zero => simp | succ t ih => simp [Function.iterate_succ_apply', ih, map_sub]
      rw [hsub_lin, Polynomial.eval_sub, sub_eq_zero]
      have hRHS_d : (Polynomial.derivative^[j] RHS).eval (α a) =
          (Polynomial.derivative^[j] (A a * omegaPoly α (S.erase a) ^ (r + 1))).eval (α a) := by
        have hsum_lin : ∀ t (f : Fin q → ℂ[X]),
            Polynomial.derivative^[t] (∑ c ∈ S, f c) = ∑ c ∈ S, Polynomial.derivative^[t] (f c) := by
          intro t f; induction t with | zero => simp | succ t ih => simp [Function.iterate_succ_apply', ih, map_sum]
        simp only [RHS, hsum_lin, Polynomial.eval_finset_sum]
        rw [Finset.sum_eq_single a]
        intro b hb hba
        have hdvd : (Polynomial.X - Polynomial.C (α a)) ^ (r + 1) ∣ omegaPoly α (S.erase b) ^ (r + 1) :=
          pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hba.symm, ha⟩)) (r + 1)
        exact (omegaPoly_pow_dvd_iff hα {a} (r + 1) _).mp
          (by simpa [omegaPoly] using dvd_mul_of_dvd_right hdvd (A b)) a (mem_singleton_self a) j hj
        intro h; exact absurd ha h
      rw [hRHS_d]
      -- Match via the exact same `target` formula.
      let target : ℂ → ℂ := fun t => H.eval t / (omegaPoly α (S.erase a)).eval t ^ (r + 1)
      have hA_d : ∀ i < r + 1, iteratedDeriv i (fun t : ℂ => (A a).eval t) (α a) =
          iteratedDeriv i target (α a) := by
        intro i hi
        rw [iteratedDeriv_poly_eval]
        have hterm : ∀ k : Fin (r + 1),
            (Polynomial.derivative^[i] ((Polynomial.X - Polynomial.C (α a)) ^ k.1)).eval (α a) =
              if k.1 = i then (i.factorial : ℂ) else 0 := by
          intro k
          have hshift : ∀ t d : ℕ,
              Polynomial.derivative^[t] ((Polynomial.X - Polynomial.C (α a)) ^ d) =
                ((Nat.descFactorial d t : ℕ) : ℂ) • (Polynomial.X - Polynomial.C (α a)) ^ (d - t) := by
            intro t d; induction t with
            | zero => simp
            | succ t iht =>
              rw [Function.iterate_succ_apply', iht, Polynomial.derivative_smul]
              by_cases hlt : t < d
              · rw [show d - t = (d - t - 1) + 1 by omega, Polynomial.derivative_pow,
                  Polynomial.derivative_X_sub_C, mul_one, show d - (t + 1) = d - t - 1 by omega]
                ext e; simp [Polynomial.coeff_smul, smul_eq_mul, Nat.descFactorial_succ,
                  add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_natCast_mul]
                have hdt : ((d - t - 1 : ℕ) : ℂ) + 1 = ((d - t : ℕ) : ℂ) := by
                  exact_mod_cast (by omega : d - t - 1 + 1 = d - t)
                linear_combination ((d.descFactorial t : ℕ) : ℂ) *
                  (((Polynomial.X - Polynomial.C (α a)) ^ (d - t - 1)).coeff e) * hdt
              · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, Polynomial.derivative_one, smul_zero,
                  Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_smul]
          rw [hshift i k.1, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
          split_ifs with heq
          · subst heq; simp [Nat.descFactorial_self]
          · by_cases hlt : k.1 < i
            · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]
            · rw [zero_pow (by omega), mul_zero]
        have hlin : ∀ t (f : Fin (r + 1) → ℂ[X]),
            Polynomial.derivative^[t] (∑ k, f k) = ∑ k, Polynomial.derivative^[t] (f k) := by
          intro t f; induction t with | zero => simp | succ t ih => simp [Function.iterate_succ_apply', ih, map_sum]
        have hC : ∀ t (c : ℂ) (P : ℂ[X]),
            Polynomial.derivative^[t] (Polynomial.C c * P) = Polynomial.C c * Polynomial.derivative^[t] P := by
          intro t c P; induction t with | zero => simp | succ t ih => simp [Function.iterate_succ_apply', ih]
        simp only [A, hlin, hC, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, hterm]
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · dsimp only [target]
          rw [if_pos rfl]
          have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
          field_simp [hfi]
        · intro k _ hne; rw [if_neg (fun h => hne (Fin.ext h)), mul_zero]
        · intro h; exact absurd (mem_univ _) h
      have hQne : (omegaPoly α (S.erase a)).eval (α a) ≠ 0 := by
        rw [omegaPoly_eval]
        exact Finset.prod_ne_zero_iff.mpr fun c hc => sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hc).symm)
      rw [← iteratedDeriv_poly_eval, ← iteratedDeriv_poly_eval]
      have hfun : (fun t : ℂ => (A a * omegaPoly α (S.erase a) ^ (r + 1)).eval t) =
          fun t : ℂ => (A a).eval t * (omegaPoly α (S.erase a)).eval t ^ (r + 1) := funext fun t => by simp
      rw [hfun]
      change iteratedDeriv j (fun t : ℂ => H.eval t) (α a) =
        iteratedDeriv j ((fun t : ℂ => (A a).eval t) * (fun t : ℂ => (omegaPoly α (S.erase a)).eval t ^ (r + 1))) (α a)
      rw [iteratedDeriv_mul (((contDiff_poly_eval (A a)).contDiffAt).of_le (by simp))
        ((((contDiff_poly_eval (omegaPoly α (S.erase a))).pow (r + 1)).contDiffAt).of_le (by simp))]
      have hcongr : ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℂ) * iteratedDeriv i (fun t => (A a).eval t) (α a) *
              iteratedDeriv (j - i) (fun t => (omegaPoly α (S.erase a)).eval t ^ (r + 1)) (α a) =
          ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℂ) * iteratedDeriv i target (α a) *
              iteratedDeriv (j - i) (fun t => (omegaPoly α (S.erase a)).eval t ^ (r + 1)) (α a) :=
        Finset.sum_congr rfl fun i hi => by rw [hA_d i (by have := Finset.mem_range.mp hi; omega)]
      rw [hcongr, ← iteratedDeriv_mul ((contDiffAt_poly_div_pow H _ (r + 1) hQne).of_le (by simp))
        ((((contDiff_poly_eval (omegaPoly α (S.erase a))).pow (r + 1)).contDiffAt).of_le (by simp))]
      have hopen : IsOpen {t : ℂ | (omegaPoly α (S.erase a)).eval t ^ (r + 1) ≠ 0} :=
        isOpen_ne.preimage ((contDiff_poly_eval (omegaPoly α (S.erase a))).continuous.pow (r + 1))
      have hev_eq : (fun t : ℂ => target t * (omegaPoly α (S.erase a)).eval t ^ (r + 1)) =ᶠ[nhds (α a)]
          fun t : ℂ => H.eval t := by
        filter_upwards [hopen.mem_nhds (pow_ne_zero (r + 1) hQne)] with t ht
        exact div_mul_cancel₀ _ ht
      exact (Filter.EventuallyEq.iteratedDeriv_eq j hev_eq).symm
    have h0 := heval_inj (hdiff.trans (map_zero evalMap).symm)
    exact sub_eq_zero.mp (congrArg Subtype.val h0)
  -- Compare coefficient of `X^{m - 1}` on both sides of `H = RHS`.
  have hcm := congrArg (fun P : ℂ[X] => P.coeff (m - 1)) heq_HR
  have hH_coeff : H.coeff (m - 1) = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hH)
  dsimp only at hcm
  rw [hH_coeff, show RHS.coeff (m - 1) = ∑ a ∈ S, (A a * omegaPoly α (S.erase a) ^ (r + 1)).coeff (m - 1) from
    Polynomial.finset_sum_coeff _ _ _] at hcm
  rw [hcm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hmon : (omegaPoly α (S.erase a) ^ (r + 1)).Monic := (omegaPoly_monic α _).pow (r + 1)
  have hdQ : (omegaPoly α (S.erase a) ^ (r + 1)).natDegree = (S.card - 1) * (r + 1) := by
    rw [Polynomial.natDegree_pow, omegaPoly_natDegree, Finset.card_erase_of_mem ha, mul_comm]
  have hm_eq : m - 1 = r + (S.card - 1) * (r + 1) := by
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
    change S.card * (r + 1) - 1 = _
    cases hSc : S.card with | zero => omega | succ k => simp [Nat.succ_mul]; omega
  have hlead : (A a * omegaPoly α (S.erase a) ^ (r + 1)).coeff (m - 1) = (A a).coeff r := by
    rw [hm_eq, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (r, (S.card - 1) * (r + 1))]
    · rw [← hdQ, hmon.coeff_natDegree, mul_one]
    · intro ⟨u, v⟩ huv hne
      have hsum : u + v = r + (S.card - 1) * (r + 1) := Finset.mem_antidiagonal.mp huv
      by_cases hu : r < u
      · have : (A a).coeff u = 0 := Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp (hA_deg a ha)) (by exact_mod_cast hu))
        rw [this, zero_mul]
      · have hv : (S.card - 1) * (r + 1) < v := by
          by_contra hle; exact hne (Prod.ext (by omega) (by omega))
        have : (omegaPoly α (S.erase a) ^ (r + 1)).coeff v = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdQ]; exact hv)
        rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : r + (S.card - 1) * (r + 1) = r + (S.card - 1) * (r + 1))) h
  rw [hlead]
  -- Extract coefficient `r` of `A a`.
  have hA_coeff : (A a).coeff r = (r.factorial : ℂ)⁻¹ *
      iteratedDeriv r (fun t : ℂ => H.eval t / (omegaPoly α (S.erase a)).eval t ^ (r + 1)) (α a) := by
    simp only [A, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
    rw [Finset.sum_eq_single ⟨r, by omega⟩]
    · have hm : ((Polynomial.X - Polynomial.C (α a) : ℂ[X]) ^ r).Monic :=
        (Polynomial.monic_X_sub_C _).pow r
      have hd : ((Polynomial.X - Polynomial.C (α a) : ℂ[X]) ^ r).natDegree = r := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hcoeff1 : ((Polynomial.X - Polynomial.C (α a) : ℂ[X]) ^ r).coeff r = 1 := by
        simpa [hd] using hm.coeff_natDegree
      rw [show (⟨r, by omega⟩ : Fin (r + 1)).1 = r from rfl, hcoeff1, mul_one]
    · intro j _ hne
      have hlt : j.1 < r := by
        have hj2 : j.1 < r + 1 := j.2
        have hne' : j.1 ≠ r := fun h => hne (Fin.ext h)
        omega
      have hd : ((Polynomial.X - Polynomial.C (α a) : ℂ[X]) ^ j.1).natDegree < r := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]; exact hlt
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  exact hA_coeff.symm

private lemma dual_surj_of_inj {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] (ι → κ → ℂ)) (hT : Function.Injective T)
    (ℓ : V →ₗ[ℂ] ℂ) :
    ∃ φ : ι → κ → ℂ, ∀ v : V, ∑ a : ι, ∑ j : κ, φ a j * T v a j = ℓ v := by
  obtain ⟨L, hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  let ℓ' : (ι → κ → ℂ) →ₗ[ℂ] ℂ := ℓ.comp L
  refine ⟨fun a j => ℓ' (Pi.single a (Pi.single j (1 : ℂ))), fun v => ?_⟩
  have hv : T v = ∑ a : ι, ∑ j : κ,
      T v a j • (Pi.single a (Pi.single j (1 : ℂ)) : ι → κ → ℂ) := by
    funext a j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hne; simp [Pi.single_eq_of_ne hne.symm]
      · intro h; exact absurd (mem_univ j) h
    · intro a' _ hne; exact Finset.sum_eq_zero fun j' _ => by simp [Pi.single_eq_of_ne hne.symm]
    · intro h; exact absurd (mem_univ a) h
  have hl : ℓ' (T v) = ℓ v := by
    change ℓ ((L.comp T) v) = ℓ v; rw [hL]; rfl
  calc ∑ a : ι, ∑ j : κ, ℓ' (Pi.single a (Pi.single j (1 : ℂ))) * T v a j
      = ∑ a : ι, ∑ j : κ, T v a j * ℓ' (Pi.single a (Pi.single j (1 : ℂ))) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ℓ' (∑ a : ι, ∑ j : κ, T v a j • (Pi.single a (Pi.single j (1 : ℂ)) : ι → κ → ℂ)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ => (smul_eq_mul _ _).symm.trans (map_smul _ _ _).symm
    _ = ℓ' (T v) := congrArg ℓ' hv.symm
    _ = ℓ v := hl

private lemma residue_map_unique {p r n : ℕ} {α : Fin (2 * p + 1) → ℂ}
    (hα : Function.Injective α) (hn_le : n ≤ (p + 1) * (r + 1))
    (S : Finset (Fin (2 * p + 1))) (hS : S.card = p + 1)
    (φ : ↥S → Fin (r + 1) → ℂ)
    (hφ : ∀ f : Polynomial.degreeLT ℂ n,
      ∑ a : ↥S, ∑ j : Fin (r + 1), φ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1) = 0) :
    let D := (p + 1) * (r + 1) - n
    ∃! R : Polynomial.degreeLT ℂ D, ∀ (a : ↥S) (j : Fin (r + 1)),
      ((j.1.factorial : ℂ) * ((r - j.1).factorial : ℂ))⁻¹ *
        iteratedDeriv (r - j.1)
          (fun t : ℂ => R.1.eval t / (omegaPoly α (S.erase a.1)).eval t ^ (r + 1)) (α a.1) = φ a j := by
  classical
  intro D
  let ann : Submodule ℂ (S → Fin (r + 1) → ℂ) :=
    { carrier := {φ | ∀ f : Polynomial.degreeLT ℂ n,
        ∑ a : {x : Fin (2 * p + 1) // x ∈ S}, ∑ j : Fin (r + 1),
          φ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1) = 0}
      add_mem' := fun {φ₁ φ₂} h1 h2 f => by
        have hadd : (∑ a, ∑ j, φ₁ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1)) +
            (∑ a, ∑ j, φ₂ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1)) = 0 := by
          rw [h1 f, h2 f, add_zero]
        rw [← Finset.sum_add_distrib] at hadd
        rw [← hadd]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by change (φ₁ a j + φ₂ a j) * _ = _; ring
      zero_mem' := fun _ => by simp
      smul_mem' := fun c _ h1 f => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h1 f, mul_zero] }
  have hS_card : S.card = p + 1 := hS
  let resFn (R : Polynomial.degreeLT ℂ D) (a : S) (j : Fin (r + 1)) : ℂ :=
    ((j.1.factorial : ℂ) * ((r - j.1).factorial : ℂ))⁻¹ *
      iteratedDeriv (r - j.1)
        (fun t : ℂ => R.1.eval t / (omegaPoly α (S.erase a.1)).eval t ^ (r + 1)) (α a.1)
  have hres_mem : ∀ R : Polynomial.degreeLT ℂ D, resFn R ∈ ann := by
    intro R f
    by_cases hR0 : R.1 = 0
    · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => by
        dsimp only [resFn]; rw [hR0]; simp only [Polynomial.eval_zero, zero_div,
          iteratedDeriv_const_zero_fun, mul_zero, zero_mul]
    by_cases hf0 : f.1 = 0
    · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => by
        rw [hf0, deriv_iter_zero, Polynomial.eval_zero, mul_zero]
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hH_mem : R.1 * f.1 ∈ Polynomial.degreeLT ℂ (S.card * (r + 1) - 1) := by
      apply mem_degreeLT_of_natDegree_lt; right
      have hRlt : R.1.natDegree < D := by
        have := Polynomial.mem_degreeLT.mp R.2
        rw [Polynomial.degree_eq_natDegree hR0] at this; exact_mod_cast this
      have hflt : f.1.natDegree < n := by
        have := Polynomial.mem_degreeLT.mp f.2
        rw [Polynomial.degree_eq_natDegree hf0] at this; exact_mod_cast this
      refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
      rw [hS_card]; omega
    have hres := algebraic_residue_sum_zero hα S hS_ne hH_mem
    rw [← Finset.sum_coe_sort S] at hres
    rw [← hres]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hQne : (omegaPoly α (S.erase a.1)).eval (α a.1) ≠ 0 := by
      rw [omegaPoly_eval]
      exact Finset.prod_ne_zero_iff.mpr fun c hc =>
        sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hc).symm)
    have hfun : (fun t : ℂ => (R.1 * f.1).eval t / (omegaPoly α (S.erase a.1)).eval t ^ (r + 1)) =
        (fun t : ℂ => R.1.eval t / (omegaPoly α (S.erase a.1)).eval t ^ (r + 1)) * (fun t : ℂ => f.1.eval t) :=
      funext fun t => by simp [Pi.mul_apply, mul_div_right_comm]
    rw [hfun, iteratedDeriv_mul ((contDiffAt_poly_div_pow R.1 _ (r + 1) hQne).of_le (by simp))
      ((contDiff_poly_eval f.1).contDiffAt.of_le (by simp)), Finset.mul_sum]
    rw [show (∑ j : Fin (r + 1), resFn R a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1)) =
        ∑ i ∈ Finset.range (r + 1),
          ((i.factorial : ℂ) * ((r - i).factorial : ℂ))⁻¹ *
            iteratedDeriv (r - i) (fun t => R.1.eval t / (omegaPoly α (S.erase a.1)).eval t ^ (r + 1)) (α a.1) *
            (Polynomial.derivative^[i] f.1).eval (α a.1) from by
      rw [← Fin.sum_univ_eq_sum_range]]
    rw [← Finset.sum_flip]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i ≤ r := by have := Finset.mem_range.mp hi; omega
    rw [Nat.sub_sub_self hir, iteratedDeriv_poly_eval]
    have hch : (Nat.choose r i : ℂ) =
        (r.factorial : ℂ) * ((i.factorial : ℂ) * ((r - i).factorial : ℂ))⁻¹ := by
      have hc := Nat.choose_mul_factorial_mul_factorial hir
      have hfac : ((i.factorial : ℂ) * ((r - i).factorial : ℂ)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      rw [eq_mul_inv_iff_mul_eq₀ hfac]
      exact_mod_cast (by rw [← mul_assoc]; exact hc : r.choose i * (i.factorial * (r - i).factorial) = r.factorial)
    rw [hch]
    have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hrf]
  let resLin : Polynomial.degreeLT ℂ D →ₗ[ℂ] ann :=
    { toFun := fun R => ⟨resFn R, hres_mem R⟩
      map_add' := fun R₁ R₂ => Subtype.ext (funext fun a => funext fun j => by
        have hQne : (omegaPoly α (S.erase a.1)).eval (α a.1) ≠ 0 := by
          rw [omegaPoly_eval]
          exact Finset.prod_ne_zero_iff.mpr fun c hc =>
            sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hc).symm)
        have hfun : (fun t : ℂ => (R₁.1 + R₂.1).eval t / (omegaPoly α (S.erase a.1)).eval t ^ (r + 1)) =
            (fun t => R₁.1.eval t / (omegaPoly α (S.erase a.1)).eval t ^ (r + 1)) +
            (fun t => R₂.1.eval t / (omegaPoly α (S.erase a.1)).eval t ^ (r + 1)) :=
          funext fun t => by simp [Pi.add_apply, add_div]
        dsimp only [resFn, Submodule.coe_add, Pi.add_apply]
        rw [hfun, iteratedDeriv_add
          ((contDiffAt_poly_div_pow R₁.1 _ (r + 1) hQne).of_le (by simp))
          ((contDiffAt_poly_div_pow R₂.1 _ (r + 1) hQne).of_le (by simp)), mul_add])
      map_smul' := fun c R => Subtype.ext (funext fun a => funext fun j => by
        have hQne : (omegaPoly α (S.erase a.1)).eval (α a.1) ≠ 0 := by
          rw [omegaPoly_eval]
          exact Finset.prod_ne_zero_iff.mpr fun d hd =>
            sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hd).symm)
        have hfun : (fun t : ℂ => (c • R.1).eval t / (omegaPoly α (S.erase a.1)).eval t ^ (r + 1)) =
            fun t => c * (R.1.eval t / (omegaPoly α (S.erase a.1)).eval t ^ (r + 1)) :=
          funext fun t => by rw [Polynomial.eval_smul, smul_eq_mul, mul_div_assoc]
        dsimp only [resFn, SetLike.val_smul, Pi.smul_apply, RingHom.id_apply]
        rw [hfun, iteratedDeriv_const_mul c ((contDiffAt_poly_div_pow R.1 _ (r + 1) hQne).of_le (by simp)), smul_eq_mul]
        ring) }
  have hinj : Function.Injective resLin := by
    intro R₁ R₂ hEq
    have hR : ∀ (a : S) (j : Fin (r + 1)), resFn (R₁ - R₂) a j = 0 := by
      intro a j
      have h1 : resLin (R₁ - R₂) = 0 := by rw [map_sub, hEq, sub_self]
      exact congrFun (congrFun (congrArg Subtype.val h1) a) j
    set R : Polynomial.degreeLT ℂ D := R₁ - R₂
    have hderiv0 : ∀ a ∈ S, ∀ m < r + 1, (Polynomial.derivative^[m] R.1).eval (α a) = 0 := by
      intro a ha m hm
      have hQne : (omegaPoly α (S.erase a)).eval (α a) ≠ 0 := by
        rw [omegaPoly_eval]
        exact Finset.prod_ne_zero_iff.mpr fun c hc =>
          sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hc).symm)
      have hh0 : ∀ i ≤ m, iteratedDeriv i (fun t : ℂ => R.1.eval t / (omegaPoly α (S.erase a)).eval t ^ (r + 1)) (α a) = 0 := by
        intro i hi
        have hv := hR ⟨a, ha⟩ ⟨r - i, by omega⟩
        dsimp only [resFn] at hv
        rw [Nat.sub_sub_self (by omega)] at hv
        have hfac : ((Nat.factorial (r - i) : ℂ) * (Nat.factorial i : ℂ))⁻¹ ≠ 0 :=
          inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
        exact (mul_eq_zero.mp hv).resolve_left hfac
      rw [← iteratedDeriv_poly_eval]
      have hopen : IsOpen {t : ℂ | (omegaPoly α (S.erase a)).eval t ^ (r + 1) ≠ 0} :=
        isOpen_ne.preimage ((contDiff_poly_eval (omegaPoly α (S.erase a))).continuous.pow (r + 1))
      have hev_eq : (fun t : ℂ => R.1.eval t) =ᶠ[nhds (α a)]
          (fun t : ℂ => R.1.eval t / (omegaPoly α (S.erase a)).eval t ^ (r + 1)) *
          (fun t : ℂ => (omegaPoly α (S.erase a)).eval t ^ (r + 1)) := by
        filter_upwards [hopen.mem_nhds (pow_ne_zero (r + 1) hQne)] with t ht
        exact (div_mul_cancel₀ _ ht).symm
      rw [Filter.EventuallyEq.iteratedDeriv_eq m hev_eq,
        iteratedDeriv_mul ((contDiffAt_poly_div_pow R.1 _ (r + 1) hQne).of_le (by simp))
          ((((contDiff_poly_eval (omegaPoly α (S.erase a))).pow (r + 1)).contDiffAt).of_le (by simp))]
      exact Finset.sum_eq_zero fun i hi => by
        rw [hh0 i (by have := Finset.mem_range.mp hi; omega), mul_zero, zero_mul]
    have hdvd := (omegaPoly_pow_dvd_iff hα S (r + 1) R.1).mpr hderiv0
    have hR0 : R.1 = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      rw [Polynomial.natDegree_pow, omegaPoly_natDegree, hS_card] at hle
      have hlt : R.1.natDegree < D := by
        have := Polynomial.mem_degreeLT.mp R.2
        rw [Polynomial.degree_eq_natDegree hne] at this; exact_mod_cast this
      rw [mul_comm] at hle; dsimp only [D] at hlt; omega
    exact sub_eq_zero.mp (Subtype.ext hR0)
  -- Compute `finrank ann = D` using Hermite interpolation isomorphism.
  let m := (p + 1) * (r + 1)
  let evalMap : Polynomial.degreeLT ℂ m →ₗ[ℂ] (S → Fin (r + 1) → ℂ) :=
    { toFun := fun f a j => (Polynomial.derivative^[j.1] f.1).eval (α a.1)
      map_add' := fun f g => funext fun a => funext fun j => by
        change (Polynomial.derivative^[j.1] (f.1 + g.1)).eval (α a.1) = _
        rw [deriv_iter_add, Polynomial.eval_add]; rfl
      map_smul' := fun c f => funext fun a => funext fun j => by
        change (Polynomial.derivative^[j.1] (c • f.1)).eval (α a.1) = _
        rw [deriv_iter_smul, Polynomial.eval_smul]; rfl }
  have heval_inj : Function.Injective evalMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    have hdvd := (omegaPoly_pow_dvd_iff hα S (r + 1) f.1).mpr fun a ha j hj =>
      congrFun (congrFun hf ⟨a, ha⟩) ⟨j, hj⟩
    apply Subtype.ext
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [Polynomial.natDegree_pow, omegaPoly_natDegree, hS_card] at hle
    have hlt : f.1.natDegree < m := by
      have := Polynomial.mem_degreeLT.mp f.2
      rw [Polynomial.degree_eq_natDegree hne] at this; exact_mod_cast this
    rw [mul_comm] at hle; dsimp only [m] at hlt; omega
  have hdom : Module.finrank ℂ (S → Fin (r + 1) → ℂ) = m := by
    have h1 : Module.finrank ℂ (Fin (r + 1) → ℂ) = r + 1 := by
      rw [Module.finrank_pi, Fintype.card_fin]
    rw [Module.finrank_pi_fintype]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hS_card, smul_eq_mul]
  have heval_bij : Function.Bijective evalMap :=
    ⟨heval_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [degreeLT_finrank, hdom])).mp heval_inj⟩
  obtain ⟨evalEquiv, hev_apply⟩ : ∃ e : Polynomial.degreeLT ℂ m ≃ₗ[ℂ] (S → Fin (r + 1) → ℂ),
      ∀ f, e f = evalMap f := ⟨LinearEquiv.ofBijective evalMap heval_bij, fun _ => rfl⟩
  let incN : Polynomial.degreeLT ℂ n →ₗ[ℂ] Polynomial.degreeLT ℂ m :=
    Submodule.inclusion fun f hf => by
      rw [Polynomial.mem_degreeLT] at hf ⊢
      exact lt_of_lt_of_le hf (WithBot.coe_le_coe.mpr hn_le)
  let rest : (S → Fin (r + 1) → ℂ) →ₗ[ℂ] (Polynomial.degreeLT ℂ n →ₗ[ℂ] ℂ) :=
    { toFun := fun φ =>
        { toFun := fun f => ∑ a : S, ∑ j : Fin (r + 1), φ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1)
          map_add' := fun f g => by
            calc ∑ a : S, ∑ j : Fin (r + 1), φ a j * (Polynomial.derivative^[j.1] (f + g).1).eval (α a.1)
                = ∑ a : S, ∑ j : Fin (r + 1),
                    (φ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1) +
                     φ a j * (Polynomial.derivative^[j.1] g.1).eval (α a.1)) :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by
                    rw [Submodule.coe_add, deriv_iter_add, Polynomial.eval_add, mul_add]
              _ = ∑ a : S,
                    ((∑ j : Fin (r + 1), φ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1)) +
                     (∑ j : Fin (r + 1), φ a j * (Polynomial.derivative^[j.1] g.1).eval (α a.1))) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib
              _ = _ := Finset.sum_add_distrib
          map_smul' := fun c f => by
            have h1 : ∀ a : S, ∑ j : Fin (r + 1),
                φ a j * (Polynomial.derivative^[j.1] (c • f).1).eval (α a.1) =
                c * ∑ j : Fin (r + 1), φ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1) := by
              intro a; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [SetLike.val_smul, deriv_iter_smul, Polynomial.eval_smul, smul_eq_mul]; ring
            calc ∑ a : S, ∑ j : Fin (r + 1), φ a j * (Polynomial.derivative^[j.1] (c • f).1).eval (α a.1)
                = ∑ a : S, c * ∑ j : Fin (r + 1), φ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1) :=
                  Finset.sum_congr rfl fun a _ => h1 a
              _ = c * ∑ a : S, ∑ j : Fin (r + 1), φ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1) :=
                  (Finset.mul_sum _ _ _).symm }
      map_add' := fun φ₁ φ₂ => LinearMap.ext fun f => by
        calc ∑ a : S, ∑ j : Fin (r + 1), (φ₁ a j + φ₂ a j) * (Polynomial.derivative^[j.1] f.1).eval (α a.1)
            = ∑ a : S, ∑ j : Fin (r + 1),
                (φ₁ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1) +
                 φ₂ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => add_mul _ _ _
          _ = ∑ a : S,
                ((∑ j : Fin (r + 1), φ₁ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1)) +
                 (∑ j : Fin (r + 1), φ₂ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib
          _ = _ := Finset.sum_add_distrib
      map_smul' := fun c φ => LinearMap.ext fun f => by
        calc ∑ a : S, ∑ j : Fin (r + 1), (c * φ a j) * (Polynomial.derivative^[j.1] f.1).eval (α a.1)
            = ∑ a : S, c * ∑ j : Fin (r + 1), φ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1) :=
              Finset.sum_congr rfl fun a _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
          _ = c * ∑ a : S, ∑ j : Fin (r + 1), φ a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1) :=
              (Finset.mul_sum _ _ _).symm }
  have hker_eq : LinearMap.ker rest = ann := by
    ext φ
    exact ⟨fun h f => congrArg (fun g : Polynomial.degreeLT ℂ n →ₗ[ℂ] ℂ => g f) h,
           fun h => LinearMap.ext fun f => h f⟩
  have hrest_surj : Function.Surjective rest := fun ℓ => by
    obtain ⟨φ, hφ⟩ := dual_surj_of_inj (evalMap.comp incN)
      (heval_inj.comp (Submodule.inclusion_injective _)) ℓ
    exact ⟨φ, LinearMap.ext hφ⟩
  have hann_dim : Module.finrank ℂ ann = D := by
    have hrn := LinearMap.finrank_range_add_finrank_ker rest
    rw [LinearMap.range_eq_top.mpr hrest_surj, finrank_top, hker_eq] at hrn
    have hdom' : Module.finrank ℂ (S → Fin (r + 1) → ℂ) = m := hdom
    have hcod : Module.finrank ℂ (Polynomial.degreeLT ℂ n →ₗ[ℂ] ℂ) = n := by
      rw [Module.finrank_linearMap, degreeLT_finrank, Module.finrank_self, mul_one]
    rw [hdom', hcod] at hrn
    dsimp only [D, m] at *; omega
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := resLin) (by rw [degreeLT_finrank, hann_dim])).mp hinj
  obtain ⟨R, hR⟩ := hsurj ⟨φ, hφ⟩
  refine ⟨R, fun a j => congrFun (congrFun (congrArg Subtype.val hR) a) j, fun R' hR' => hinj ?_⟩
  exact Subtype.ext (funext fun a => funext fun j =>
    (hR' a j).trans (congrFun (congrFun (congrArg Subtype.val hR) a) j).symm)

/-- **Theorem 3.3(4) (Cauchy-residue cokernel representation).** -/
theorem theorem_3_3_part4 {p r n : ℕ} {α : Fin (2 * p + 1) → ℂ}
    (hα : Function.Injective α) (b : Fin (r + 1) → ℕ) (hb : ∑ i, b i = n)
    (hb_pos : ∀ j, 1 ≤ b j) (hb_le : ∀ j, b j ≤ p + 1)
    (P : SubFin (2 * p + 1) (p + 1) → ∀ j : Fin (r + 1), Polynomial.degreeLT ℂ (b j)) :
    let q := 2 * p + 1
    let D := (p + 1) * (r + 1) - n
    let y : SubFin q (p + 1) × Fin n → ℂ := fun ⟨J, c⟩ =>
      let jc := (sigmaFinEquiv b hb).symm c
      (P J jc.1).1.coeff jc.2.1
    (koszulFlat p (jetTensor q r n α b hb))ᵀ.mulVec y = 0 ↔
      ∃! R : SubFin q p → Polynomial.degreeLT ℂ D,
        ∀ (I : SubFin q p) (a : Fin q) (ha : a ∉ I.1) (j : Fin (r + 1)),
          let J : SubFin q (p + 1) := ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩
          kSign I.1 a * (P J j).1.eval (α a) =
            ((j.1.factorial : ℂ) * ((r - j.1).factorial : ℂ))⁻¹ *
              iteratedDeriv (r - j.1)
                (fun t : ℂ => (R I).1.eval t / (omegaPoly α J.1ᶜ).eval t ^ (r + 1)) (α a) := by
  classical
  intro q D y
  let _ := hb_pos
  have hn_le : n ≤ (p + 1) * (r + 1) := by
    calc n = ∑ j : Fin (r + 1), b j := hb.symm
      _ ≤ ∑ _j : Fin (r + 1), (p + 1) := Finset.sum_le_sum fun j _ => hb_le j
      _ = (p + 1) * (r + 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  -- Rewrite transpose equation as vanishing of `Λ_I` on `degreeLT n` for every `I`.
  have htr_iff : (koszulFlat p (jetTensor q r n α b hb))ᵀ.mulVec y = 0 ↔
      ∀ (I : SubFin q p) (f : Polynomial.degreeLT ℂ n),
        ∑ a : {x : Fin q // x ∈ I.1ᶜ}, kSign I.1 a.1 *
          ∑ j : Fin (r + 1), (P ⟨insert a.1 I.1, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.2), I.2]⟩ j).1.eval (α a.1) *
            (Polynomial.derivative^[j.1] f.1).eval (α a.1) = 0 := by
    have hentry : ∀ (I : SubFin q p) (m : Fin n),
        ((koszulFlat p (jetTensor q r n α b hb))ᵀ.mulVec y) (I, m) =
          ∑ a : {x : Fin q // x ∈ I.1ᶜ}, kSign I.1 a.1 *
            ∑ j : Fin (r + 1),
              (P ⟨insert a.1 I.1, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.2), I.2]⟩ j).1.eval (α a.1) *
                (Polynomial.derivative^[j.1] (Polynomial.X ^ m.1)).eval (α a.1) := by
      intro I m
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, koszulFlat]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul]
      have hswap : (∑ J : SubFin q (p + 1), ∑ c : Fin n,
          (∑ a : Fin q, if a ∉ I.1 ∧ insert a I.1 = J.1 then
            (-1 : ℂ) ^ (I.1.filter fun x => x < a).card * jetTensor q r n α b hb a m c else 0) * y (J, c)) =
          ∑ a : Fin q, ∑ J : SubFin q (p + 1), ∑ c : Fin n,
            if a ∉ I.1 ∧ insert a I.1 = J.1 then
              kSign I.1 a * jetTensor q r n α b hb a m c * y (J, c) else 0 := by
        calc _ = ∑ J : SubFin q (p + 1), ∑ a : Fin q, ∑ c : Fin n,
                if a ∉ I.1 ∧ insert a I.1 = J.1 then
                  kSign I.1 a * jetTensor q r n α b hb a m c * y (J, c) else 0 :=
              Finset.sum_congr rfl fun J _ => by
                simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
                split_ifs
                · simp only [kSign]
                · simp
          _ = _ := Finset.sum_comm
      trans (∑ J : SubFin q (p + 1), ∑ c : Fin n,
          (∑ a : Fin q, if a ∉ I.1 ∧ insert a I.1 = J.1 then
            (-1 : ℂ) ^ (I.1.filter fun x => x < a).card * jetTensor q r n α b hb a m c else 0) * y (J, c))
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
      trans (∑ a : Fin q, ∑ J : SubFin q (p + 1), ∑ c : Fin n,
          if a ∉ I.1 ∧ insert a I.1 = J.1 then
            kSign I.1 a * jetTensor q r n α b hb a m c * y (J, c) else 0)
      · exact hswap
      rw [← Finset.sum_subset (Finset.subset_univ I.1ᶜ) fun a _ ha => by
        have hmem : a ∈ I.1 := by simpa using ha
        exact Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun c _ => by simp [hmem]]
      rw [← Finset.sum_coe_sort I.1ᶜ]
      refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ => ?_
      have hna : a ∉ I.1 := Finset.mem_compl.mp ha
      let Ja : SubFin q (p + 1) := ⟨insert a I.1, by rw [Finset.card_insert_of_notMem hna, I.2]⟩
      rw [Finset.sum_eq_single Ja]
      · have hcond_Ja : a ∉ I.1 ∧ insert a I.1 = Ja.1 := ⟨hna, rfl⟩
        simp_rw [if_pos hcond_Ja]
        rw [← Fintype.sum_equiv (sigmaFinEquiv b hb) _ _ fun _ => rfl, Fintype.sum_sigma,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hPeval : (P Ja j).1.eval (α a) = ∑ k : Fin (b j), (P Ja j).1.coeff k.1 * (α a) ^ k.1 := by
          have h := (poly_to_coeff_equiv (b j)).right_inv (P Ja j)
          have hpol : (P Ja j).1 = ∑ k : Fin (b j), Polynomial.C ((P Ja j).1.coeff k.1) * Polynomial.X ^ k.1 :=
            (congrArg Subtype.val h).symm
          conv_lhs => rw [hpol]
          simp [Polynomial.eval_finset_sum]
        rw [hPeval, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [y]
        rw [Equiv.symm_apply_apply, jetTensor_apply_sigma]; ring
      · intro J _ hne
        exact Finset.sum_eq_zero fun c _ => if_neg fun ⟨_, hins⟩ => hne (Subtype.ext hins.symm)
      · intro h; exact absurd (mem_univ Ja) h
    constructor
    · intro h0 I f
      have hf_eq : f.1 = ∑ m : Fin n, Polynomial.C (f.1.coeff m.1) * Polynomial.X ^ m.1 := by
        exact (congrArg Subtype.val ((poly_to_coeff_equiv n).right_inv f)).symm
      have hlin : ∀ (t : ℕ), (Polynomial.derivative^[t] f.1).eval =
          fun x => ∑ m : Fin n, f.1.coeff m.1 * (Polynomial.derivative^[t] (Polynomial.X ^ m.1)).eval x := by
        intro t; funext x
        have := polyOfVec_deriv_eval (fun m : Fin n => f.1.coeff m.1) t x
        rw [show polyOfVec (fun m : Fin n => f.1.coeff m.1) = f.1 from hf_eq.symm] at this
        simpa [mul_comm] using this
      have hLHS : ∑ a : {x : Fin q // x ∈ I.1ᶜ}, kSign I.1 a.1 *
            ∑ j : Fin (r + 1), (P ⟨insert a.1 I.1, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.2), I.2]⟩ j).1.eval (α a.1) *
              (Polynomial.derivative^[j.1] f.1).eval (α a.1) =
          ∑ m : Fin n, f.1.coeff m.1 * ((koszulFlat p (jetTensor q r n α b hb))ᵀ.mulVec y) (I, m) := by
        simp_rw [hentry, Finset.mul_sum]
        have hstep1 : ∀ a : {x : Fin q // x ∈ I.1ᶜ},
            kSign I.1 a.1 * ∑ j : Fin (r + 1),
              (P ⟨insert a.1 I.1, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.2), I.2]⟩ j).1.eval (α a.1) *
                (Polynomial.derivative^[j.1] f.1).eval (α a.1) =
            ∑ m : Fin n, ∑ j : Fin (r + 1),
              f.1.coeff m.1 * (kSign I.1 a.1 *
                ((P ⟨insert a.1 I.1, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.2), I.2]⟩ j).1.eval (α a.1) *
                  (Polynomial.derivative^[j.1] (Polynomial.X ^ m.1)).eval (α a.1))) := by
          intro a
          rw [Finset.mul_sum]
          have h1 : ∀ j : Fin (r + 1),
              kSign I.1 a.1 * ((P ⟨insert a.1 I.1, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.2), I.2]⟩ j).1.eval (α a.1) *
                (Polynomial.derivative^[j.1] f.1).eval (α a.1)) =
              ∑ m : Fin n, f.1.coeff m.1 * (kSign I.1 a.1 *
                ((P ⟨insert a.1 I.1, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.2), I.2]⟩ j).1.eval (α a.1) *
                  (Polynomial.derivative^[j.1] (Polynomial.X ^ m.1)).eval (α a.1))) := by
            intro j
            rw [congrFun (hlin j.1) (α a.1), Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by ring
          simp_rw [h1]; exact Finset.sum_comm
        calc ∑ a : {x : Fin q // x ∈ I.1ᶜ}, ∑ j : Fin (r + 1),
                kSign I.1 a.1 * ((P ⟨insert a.1 I.1, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.2), I.2]⟩ j).1.eval (α a.1) *
                  (Polynomial.derivative^[j.1] f.1).eval (α a.1))
            = ∑ a : {x : Fin q // x ∈ I.1ᶜ}, kSign I.1 a.1 *
                ∑ j : Fin (r + 1), (P ⟨insert a.1 I.1, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.2), I.2]⟩ j).1.eval (α a.1) *
                  (Polynomial.derivative^[j.1] f.1).eval (α a.1) :=
              Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ a : {x : Fin q // x ∈ I.1ᶜ}, ∑ m : Fin n, ∑ j : Fin (r + 1),
                f.1.coeff m.1 * (kSign I.1 a.1 *
                  ((P ⟨insert a.1 I.1, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.2), I.2]⟩ j).1.eval (α a.1) *
                    (Polynomial.derivative^[j.1] (Polynomial.X ^ m.1)).eval (α a.1))) :=
              Finset.sum_congr rfl fun a _ => hstep1 a
          _ = ∑ m : Fin n, ∑ a : {x : Fin q // x ∈ I.1ᶜ}, ∑ j : Fin (r + 1),
                f.1.coeff m.1 * (kSign I.1 a.1 *
                  ((P ⟨insert a.1 I.1, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.2), I.2]⟩ j).1.eval (α a.1) *
                    (Polynomial.derivative^[j.1] (Polynomial.X ^ m.1)).eval (α a.1))) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun j _ => by ring
      rw [hLHS, h0]; simp
    · intro h
      funext ⟨I, m⟩
      rw [Pi.zero_apply, hentry I m]
      have hxm : (Polynomial.X ^ m.1 : ℂ[X]) ∈ Polynomial.degreeLT ℂ n :=
        mem_degreeLT_of_natDegree_lt (Or.inr (by rw [Polynomial.natDegree_X_pow]; exact m.2))
      exact h I ⟨Polynomial.X ^ m.1, hxm⟩
  -- For a fixed `I : SubFin q p`, establish unique preimage in `degreeLT D` for every annihilator element.
  -- Combine `htr_iff` with `hI_bij` for every `I`.
  have hcompl_eq : ∀ (I : SubFin q p) (a : Fin q) (ha : a ∉ I.1),
      I.1ᶜ.erase a = (insert a I.1)ᶜ := by
    intro I a _; ext x; simp [Finset.mem_erase, Finset.mem_compl]
  constructor
  · intro htr
    have hcond := htr_iff.mp htr
    have hex_R : ∀ I : SubFin q p, ∃! R : Polynomial.degreeLT ℂ D,
        ∀ (a : Fin q) (ha : a ∉ I.1) (j : Fin (r + 1)),
          let J : SubFin q (p + 1) := ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩
          kSign I.1 a * (P J j).1.eval (α a) =
            ((j.1.factorial : ℂ) * ((r - j.1).factorial : ℂ))⁻¹ *
              iteratedDeriv (r - j.1)
                (fun t : ℂ => R.1.eval t / (omegaPoly α J.1ᶜ).eval t ^ (r + 1)) (α a) := by
      intro I
      let φI : ↥(I.1ᶜ) → Fin (r + 1) → ℂ := fun a j =>
        kSign I.1 a.1 *
          (P ⟨insert a.1 I.1, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.2), I.2]⟩ j).1.eval (α a.1)
      have hφ_mem : ∀ f : Polynomial.degreeLT ℂ n,
          ∑ a : ↥(I.1ᶜ), ∑ j : Fin (r + 1), φI a j * (Polynomial.derivative^[j.1] f.1).eval (α a.1) = 0 := by
        intro f
        have := hcond I f
        rw [← this]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by dsimp only [φI]; ring
      obtain ⟨R, hR, hRuniq⟩ := residue_map_unique hα hn_le I.1ᶜ (by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega) φI hφ_mem
      refine ⟨R, fun a ha j => ?_, fun R' hR' => hRuniq R' fun ⟨a, ha⟩ j => ?_⟩
      · have hv := hR ⟨a, Finset.mem_compl.mpr ha⟩ j
        rw [hcompl_eq I a ha] at hv
        exact hv.symm
      · have h1 := hR' a (Finset.mem_compl.mp ha) j
        rw [hcompl_eq I a (Finset.mem_compl.mp ha)]
        exact h1.symm
    choose R hR hRuniq using hex_R
    exact ⟨R, fun I a ha j => hR I a ha j, fun R' hR' => funext fun I => hRuniq I (R' I) (hR' I)⟩
  · rintro ⟨R, hR, _⟩
    apply htr_iff.mpr
    intro I f
    have hres := algebraic_residue_sum_zero (r := r) hα I.1ᶜ
    have hS_card : I.1ᶜ.card = p + 1 := by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega
    have hS_ne : I.1ᶜ.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hRI0 : (R I).1 = 0
    · refine Finset.sum_eq_zero fun ⟨a, ha⟩ _ => ?_
      have hna : a ∉ I.1 := Finset.mem_compl.mp ha
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
      have hj := hR I a hna j
      simp only [hRI0, Polynomial.eval_zero, zero_div] at hj
      rw [iteratedDeriv_const_zero_fun, mul_zero] at hj
      have hks : kSign I.1 a ≠ 0 := by simp [kSign]
      rw [(mul_eq_zero.mp hj).resolve_left hks, zero_mul]
    by_cases hf0 : f.1 = 0
    · simp [hf0]
    have hH_mem : (R I).1 * f.1 ∈ Polynomial.degreeLT ℂ (I.1ᶜ.card * (r + 1) - 1) := by
      apply mem_degreeLT_of_natDegree_lt; right
      have hRlt : (R I).1.natDegree < D := by
        have := Polynomial.mem_degreeLT.mp (R I).2
        rw [Polynomial.degree_eq_natDegree hRI0] at this; exact_mod_cast this
      have hflt : f.1.natDegree < n := by
        have := Polynomial.mem_degreeLT.mp f.2
        rw [Polynomial.degree_eq_natDegree hf0] at this; exact_mod_cast this
      have hcomm1 : (p + 1) * (r + 1) = (r + 1) * (p + 1) := mul_comm _ _
      refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
      rw [hS_card]; omega
    have h0 := hres hS_ne hH_mem
    rw [← Finset.sum_coe_sort I.1ᶜ] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ => ?_
    have hna : a ∉ I.1 := Finset.mem_compl.mp ha
    have hQne : (omegaPoly α (I.1ᶜ.erase a)).eval (α a) ≠ 0 := by
      rw [omegaPoly_eval]
      exact Finset.prod_ne_zero_iff.mpr fun c hc =>
        sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hc).symm)
    rw [Finset.mul_sum]
    have hfun : (fun t : ℂ => ((R I).1 * f.1).eval t / (omegaPoly α (I.1ᶜ.erase a)).eval t ^ (r + 1)) =
        (fun t : ℂ => (R I).1.eval t / (omegaPoly α (I.1ᶜ.erase a)).eval t ^ (r + 1)) * (fun t : ℂ => f.1.eval t) :=
      funext fun t => by simp [Pi.mul_apply, mul_div_right_comm]
    rw [hfun, iteratedDeriv_mul ((contDiffAt_poly_div_pow (R I).1 _ (r + 1) hQne).of_le (by simp))
      ((contDiff_poly_eval f.1).contDiffAt.of_le (by simp)), Finset.mul_sum]
    rw [show (∑ j : Fin (r + 1), kSign I.1 a *
          ((P ⟨insert a I.1, by rw [Finset.card_insert_of_notMem hna, I.2]⟩ j).1.eval (α a) * (Polynomial.derivative^[j.1] f.1).eval (α a))) =
        ∑ i ∈ Finset.range (r + 1),
          ((i.factorial : ℂ) * ((r - i).factorial : ℂ))⁻¹ *
            iteratedDeriv (r - i) (fun t => (R I).1.eval t / (omegaPoly α (I.1ᶜ.erase a)).eval t ^ (r + 1)) (α a) *
            (Polynomial.derivative^[i] f.1).eval (α a) from by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := hR I a hna j
      dsimp only at hj
      rw [← hcompl_eq I a hna] at hj
      rw [← mul_assoc, hj]]
    rw [← Finset.sum_flip]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i ≤ r := by have := Finset.mem_range.mp hi; omega
    rw [Nat.sub_sub_self hir, iteratedDeriv_poly_eval]
    have hch : (Nat.choose r i : ℂ) =
        (r.factorial : ℂ) * ((i.factorial : ℂ) * ((r - i).factorial : ℂ))⁻¹ := by
      have hc := Nat.choose_mul_factorial_mul_factorial hir
      have hfac : ((i.factorial : ℂ) * ((r - i).factorial : ℂ)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      rw [eq_mul_inv_iff_mul_eq₀ hfac]
      exact_mod_cast (by rw [← mul_assoc]; exact hc : r.choose i * (i.factorial * (r - i).factorial) = r.factorial)
    rw [hch]
    have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hrf]

/-! ## Section 5: Theorem 3.4 (Complementary `1`-Jet Duality) -/

/-- Intermediate symmetric vector space `V(u, v)` of pairs `(ĝ, Q̂)` satisfying
`kSign I a * ĝ_I(α_a) = Q̂_{I ∪ {a}}(α_a)` for all `|I| = p, a ∉ I`. -/
private def dualSpace (p u v : ℕ) (α : Fin (2 * p + 1) → ℂ) :
    Submodule ℂ ((SubFin (2 * p + 1) p → Polynomial.degreeLT ℂ u) ×
      (SubFin (2 * p + 1) (p + 1) → Polynomial.degreeLT ℂ v)) where
  carrier := {x | ∀ (I : SubFin (2 * p + 1) p) (a : Fin (2 * p + 1)) (ha : a ∉ I.1),
    kSign I.1 a * (x.1 I).1.eval (α a) =
      (x.2 ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩).1.eval (α a)}
  add_mem' := fun hx hy I a ha => by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, Polynomial.eval_add,
      mul_add, hx I a ha, hy I a ha]
  zero_mem' := fun _ _ _ => by simp
  smul_mem' := fun c x hx I a ha => by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, SetLike.val_smul,
      Polynomial.eval_smul, smul_eq_mul]
    rw [show kSign I.1 a * (c * (x.1 I).1.eval (α a)) = c * (kSign I.1 a * (x.1 I).1.eval (α a)) by ring,
      hx I a ha]

/-- Linear equivalence `ker 𝒦_p(T_{q, (p+1, u)}^α) ≃ₗ[ℂ] V(u, p + 1 - u)` for `1 ≤ u ≤ p`. -/
private def kerEquivDualSpace {p u : ℕ} (hp : 1 ≤ p) (hu1 : 1 ≤ u) (hup : u ≤ p)
    {α : Fin (2 * p + 1) → ℂ} (hα : Function.Injective α) :
    let q := 2 * p + 1
    let v := p + 1 - u
    LinearMap.ker (koszulFlat p (jetTensor q 1 (p + 1 + u) α ![p + 1, u]
      (by simp [Fin.sum_univ_two]))).mulVecLin ≃ₗ[ℂ] dualSpace p u v α := by
  classical
  intro q v
  let hb : ∑ i : Fin 2, (![p + 1, u] : Fin 2 → ℕ) i = p + 1 + u := by simp [Fin.sum_univ_two]
  let Ω' (c : Fin q) : ℂ := (Polynomial.derivative (omegaPoly α univ)).eval (α c)
  have hΩ'_fac : ∀ (J : SubFin q (p + 1)) (a : Fin q), a ∈ J.1 →
      Ω' a = (Polynomial.derivative (omegaPoly α J.1)).eval (α a) * (omegaPoly α J.1ᶜ).eval (α a) := by
    intro J a ha
    have hsplit : omegaPoly α univ = omegaPoly α J.1 * omegaPoly α J.1ᶜ := by
      rw [omegaPoly, omegaPoly, omegaPoly, ← Finset.prod_union disjoint_compl_right,
        Finset.union_compl]
    have hJ0 : (omegaPoly α J.1).eval (α a) = 0 := by
      rw [omegaPoly_eval]; exact Finset.prod_eq_zero ha (sub_self _)
    simp only [Ω', hsplit, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      hJ0, zero_mul, add_zero]
  have hΩ'_ne : ∀ c : Fin q, Ω' c ≠ 0 := fun c =>
    omegaPoly_deriv_eval_ne_zero hα univ (mem_univ c)
  -- Lagrange isomorphism `degreeLT v ≃ₗ[ℂ] K_J` for every `J : SubFin q (p + 1)`.
  let KJ (J : SubFin q (p + 1)) : Submodule ℂ (J.1 → ℂ) :=
    { carrier := {x | ∀ k : Fin u, ∑ a : J.1, x a * (α a.1) ^ k.1 = 0}
      add_mem' := fun hx hy k => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx k, hy k, add_zero]
      zero_mem' := fun _ => by simp
      smul_mem' := fun c _ hx k => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx k, mul_zero] }
  let lagMap (J : SubFin q (p + 1)) : Polynomial.degreeLT ℂ v →ₗ[ℂ] KJ J :=
    { toFun := fun Q => ⟨fun a => Q.1.eval (α a.1) / (Polynomial.derivative (omegaPoly α J.1)).eval (α a.1),
        fun k => by
          have hmem : Q.1 * Polynomial.X ^ k.1 ∈ Polynomial.degreeLT ℂ p := by
            apply mem_degreeLT_of_natDegree_lt
            by_cases hQ0 : Q.1 = 0
            · left; simp [hQ0]
            · right
              have hQlt : Q.1.natDegree < v := by
                have := Polynomial.mem_degreeLT.mp Q.2
                rw [Polynomial.degree_eq_natDegree hQ0] at this; exact_mod_cast this
              have hmul := Polynomial.natDegree_mul_le (p := Q.1) (q := Polynomial.X ^ k.1)
              rw [Polynomial.natDegree_X_pow] at hmul
              dsimp only [v] at hQlt
              omega
          have hmem' : Q.1 * Polynomial.X ^ k.1 ∈ Polynomial.degreeLT ℂ J.1.card := by
            rw [Polynomial.mem_degreeLT]
            exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hmem) (by
              have hJcard : J.1.card = p + 1 := J.2
              change (p : WithBot ℕ) ≤ (J.1.card : WithBot ℕ)
              rw [hJcard]; exact WithBot.coe_le_coe.mpr (Nat.le_succ p))
          have hinterp := lagrange_interp_eq hα J.1 hmem'
          have hcoeff := congrArg (fun P : ℂ[X] => P.coeff p) hinterp
          have hlhs : (Q.1 * Polynomial.X ^ k.1).coeff p = 0 :=
            Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hmem)
          dsimp only at hcoeff
          rw [hlhs, Polynomial.finset_sum_coeff] at hcoeff
          rw [← Finset.sum_coe_sort J.1] at hcoeff
          rw [hcoeff]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hmon : (omegaPoly α (J.1.erase a.1)).Monic := omegaPoly_monic α _
          have hd : (omegaPoly α (J.1.erase a.1)).natDegree = p := by
            rw [omegaPoly_natDegree, Finset.card_erase_of_mem a.2, J.2]; omega
          rw [Polynomial.coeff_C_mul,
            show (omegaPoly α (J.1.erase a.1)).coeff p = 1 from by
              convert hmon.coeff_natDegree using 2; exact hd.symm,
            mul_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_div_right_comm]⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => by simp [add_div])
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => by simp [mul_div_assoc]) }
  have hlag_bij : ∀ J : SubFin q (p + 1), Function.Bijective (lagMap J) := by
    intro J
    have hinj : Function.Injective (lagMap J) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro Q hQ
      apply Subtype.ext
      refine poly_eq_zero_of_mem_degreeLT_roots hα J.1 (by rw [J.2]; omega) Q.2 fun a ha => ?_
      have hv := congrFun (congrArg Subtype.val hQ) ⟨a, ha⟩
      change Q.1.eval (α a) / (Polynomial.derivative (omegaPoly α J.1)).eval (α a) = 0 at hv
      exact (div_eq_zero_iff.mp hv).resolve_right (omegaPoly_deriv_eval_ne_zero hα J.1 ha)
    have hKJ_dim : Module.finrank ℂ (KJ J) = v := by
      let Vmat : Matrix (Fin u) J.1 ℂ := fun k a => (α a.1) ^ k.1
      have hVeq : LinearMap.ker Vmat.mulVecLin = KJ J := by
        ext x; simp only [LinearMap.mem_ker, funext_iff, Matrix.mulVecLin_apply, Matrix.mulVec,
          dotProduct, Pi.zero_apply, Vmat, KJ, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
        exact forall_congr' fun k => by simp [mul_comm]
      have hVrank : Vmat.rank = u := by
        let emb := J.1.orderEmbOfFin J.2
        let cols : Fin u ↪ J.1 := ⟨fun t => ⟨emb ⟨t.1, by omega⟩, Finset.orderEmbOfFin_mem J.1 J.2 _⟩,
          fun t₁ t₂ h => Fin.ext (by
            have := emb.injective (congrArg Subtype.val h)
            exact congrArg (fun z : Fin (p + 1) => z.1) this)⟩
        have hdet : (Vmat.submatrix id cols).det ≠ 0 := by
          have : Vmat.submatrix id cols = (Matrix.vandermonde (fun t : Fin u => α (cols t).1))ᵀ := by
            ext k t; simp [Vmat, Matrix.vandermonde_apply]
          rw [this, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
          exact fun t₁ t₂ h => cols.injective (Subtype.ext (hα h))
        have hge : u ≤ Vmat.rank := by
          have hr := rank_submatrix_le_any Vmat id cols
          rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)),
            Fintype.card_fin] at hr
          exact hr
        have hle : Vmat.rank ≤ u := by simpa using Matrix.rank_le_card_height Vmat
        omega
      have hrn := LinearMap.finrank_range_add_finrank_ker Vmat.mulVecLin
      change Vmat.rank + _ = _ at hrn
      rw [hVeq, hVrank, Module.finrank_pi, Fintype.card_coe, J.2] at hrn
      omega
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [degreeLT_finrank, hKJ_dim])).mp hinj⟩
  let lagEquiv (J : SubFin q (p + 1)) := LinearEquiv.ofBijective (lagMap J) (hlag_bij J)
  -- Forward map: `w ∈ ker ↦ (ĝ, Q̂)`.
  have hfwd_pair : ∀ (w : LinearMap.ker (koszulFlat p (jetTensor q 1 (p + 1 + u) α ![p + 1, u] hb)).mulVecLin),
      ∃ x : dualSpace p u v α,
        ∀ I, polyOfVec (fun m => w.1 (I, m)) =
          omegaPoly α I.1ᶜ * (∏ c ∈ I.1, Ω' c) • (x.1.1 I).1 := by
    intro w
    obtain ⟨g, ⟨hg_deg, hg_eq, hsys⟩, _⟩ :=
      (theorem_3_3_part3_factor hα ![p + 1, u] hb rfl w.1).mp w.2
    let xJ (J : SubFin q (p + 1)) : KJ J :=
      ⟨fun a => kSign J.1 a.1 * (omegaPoly α J.1ᶜ).eval (α a.1) *
          (g ⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩).eval (α a.1),
        fun k => by
          have hk := hsys J 1 ⟨k.1, by simp [k.2]⟩ (by simp)
          rw [← hk]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Fin.val_one, Nat.cast_one, mul_one, Nat.sub_self, Function.iterate_zero,
            id_eq, Polynomial.eval_mul]
          ring⟩
    let Q (J : SubFin q (p + 1)) : Polynomial.degreeLT ℂ v := (lagEquiv J).symm (xJ J)
    let gHat (I : SubFin q p) : Polynomial.degreeLT ℂ u :=
      (∏ c ∈ I.1, (Ω' c)⁻¹) • ⟨g I, by simpa using hg_deg I⟩
    let qHat (J : SubFin q (p + 1)) : Polynomial.degreeLT ℂ v :=
      (∏ c ∈ J.1, (Ω' c)⁻¹) • Q J
    have hmem : (gHat, qHat) ∈ dualSpace p u v α := by
      intro I a ha
      let J : SubFin q (p + 1) := ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩
      have hlag := congrFun (congrArg Subtype.val ((lagEquiv J).apply_symm_apply (xJ J)))
        ⟨a, Finset.mem_insert_self a I.1⟩
      change (Q J).1.eval (α a) / (Polynomial.derivative (omegaPoly α J.1)).eval (α a) =
        kSign J.1 a * (omegaPoly α J.1ᶜ).eval (α a) *
          (g ⟨J.1.erase a, _⟩).eval (α a) at hlag
      have hIsub : (⟨J.1.erase a, by rw [Finset.card_erase_of_mem (Finset.mem_insert_self a I.1), J.2]; omega⟩ : SubFin q p) = I :=
        Subtype.ext (Finset.erase_insert ha)
      rw [hIsub, show kSign J.1 a = kSign I.1 a from kSign_insert I.1 a] at hlag
      have hQeq : (Q J).1.eval (α a) = kSign I.1 a * Ω' a * (g I).eval (α a) := by
        have h1 := (div_eq_iff (omegaPoly_deriv_eval_ne_zero hα J.1 (Finset.mem_insert_self a I.1))).mp hlag
        rw [h1, hΩ'_fac J a (Finset.mem_insert_self a I.1)]; ring
      dsimp only [gHat, qHat]
      simp only [SetLike.val_smul, Polynomial.eval_smul, smul_eq_mul]
      rw [show (Q ⟨insert a I.1, _⟩).1.eval (α a) = kSign I.1 a * Ω' a * (g I).eval (α a) from hQeq,
        Finset.prod_insert ha]
      have hne : Ω' a ≠ 0 := hΩ'_ne a
      field_simp [hne]; ring
    refine ⟨⟨(gHat, qHat), hmem⟩, fun I => ?_⟩
    rw [hg_eq I]; congr 1
    simp only [gHat, SetLike.val_smul, smul_smul]
    have hprod : (∏ c ∈ I.1, Ω' c) * (∏ c ∈ I.1, (Ω' c)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun c _ => mul_inv_cancel₀ (hΩ'_ne c)
    rw [hprod, one_smul]
  -- Backward map: `(ĝ, Q̂) ∈ V(u, v) ↦ w ∈ ker`.
  let bwdFun (x : dualSpace p u v α) : SubFin q p × Fin (p + 1 + u) → ℂ :=
    fun ⟨I, m⟩ => (omegaPoly α I.1ᶜ * (∏ c ∈ I.1, Ω' c) • (x.1.1 I).1).coeff m.1
  have hbwd_poly : ∀ (x : dualSpace p u v α) (I : SubFin q p),
      polyOfVec (fun m => bwdFun x (I, m)) = omegaPoly α I.1ᶜ * (∏ c ∈ I.1, Ω' c) • (x.1.1 I).1 := by
    intro x I
    have hmem : omegaPoly α I.1ᶜ * (∏ c ∈ I.1, Ω' c) • (x.1.1 I).1 ∈ Polynomial.degreeLT ℂ (p + 1 + u) := by
      apply mem_degreeLT_of_natDegree_lt
      by_cases h0 : (∏ c ∈ I.1, Ω' c) • (x.1.1 I).1 = 0
      · left; simp [h0]
      · right
        have hIcard : I.1ᶜ.card = p + 1 := by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega
        have hsm : ((∏ c ∈ I.1, Ω' c) • (x.1.1 I).1).natDegree < u := by
          have := Polynomial.mem_degreeLT.mp (Submodule.smul_mem _ (∏ c ∈ I.1, Ω' c) (x.1.1 I).2)
          rw [Polynomial.degree_eq_natDegree h0] at this; exact_mod_cast this
        refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
        rw [omegaPoly_natDegree, hIcard]; omega
    exact congrArg Subtype.val ((poly_to_coeff_equiv (p + 1 + u)).right_inv ⟨_, hmem⟩)
  have hbwd_mem : ∀ x : dualSpace p u v α,
      bwdFun x ∈ LinearMap.ker (koszulFlat p (jetTensor q 1 (p + 1 + u) α ![p + 1, u] hb)).mulVecLin := by
    intro x
    rw [LinearMap.mem_ker]
    refine (theorem_3_3_part3_factor hα ![p + 1, u] hb rfl (bwdFun x)).mpr ?_
    let g (I : SubFin q p) : ℂ[X] := (∏ c ∈ I.1, Ω' c) • (x.1.1 I).1
    refine ⟨g, ⟨fun I => ?_, hbwd_poly x, ?_⟩, fun g' ⟨_, hg', _⟩ =>
      funext fun I => mul_left_cancel₀ (omegaPoly_ne_zero α I.1ᶜ) ((hg' I).symm.trans (hbwd_poly x I))⟩
    · simpa using Submodule.smul_mem _ (∏ c ∈ I.1, Ω' c) (x.1.1 I).2
    · intro J j k hj
      fin_cases j
      · exact absurd hj (by decide)
      let QJ : Polynomial.degreeLT ℂ v := (∏ c ∈ J.1, Ω' c) • x.1.2 J
      have hKJ := (lagMap J QJ).2 ⟨k.1, by simp⟩
      rw [← hKJ]
      refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ => ?_
      have hna : a ∉ J.1.erase a := Finset.notMem_erase a J.1
      have hJeq : (⟨insert a (J.1.erase a), by rw [Finset.card_insert_of_notMem hna, Finset.card_erase_of_mem ha, J.2]; omega⟩ :
          SubFin q (p + 1)) = J := Subtype.ext (Finset.insert_erase ha)
      have hx := x.2 ⟨J.1.erase a, by rw [Finset.card_erase_of_mem ha, J.2]; omega⟩ a hna
      rw [hJeq] at hx
      dsimp only
      rw [Nat.cast_one, mul_one, Nat.sub_self, Function.iterate_zero, id_eq]
      have hQJ_eval : QJ.1.eval (α a) =
          kSign J.1 a * (Polynomial.derivative (omegaPoly α J.1)).eval (α a) *
            (omegaPoly α J.1ᶜ).eval (α a) *
              (g ⟨J.1.erase a, by rw [Finset.card_erase_of_mem ha, J.2]; omega⟩).eval (α a) := by
        simp only [QJ, g, SetLike.val_smul, Polynomial.eval_smul, smul_eq_mul, ← hx,
          ← kSign_erase J.1 a]
        have hprod : ∏ c ∈ J.1, Ω' c = Ω' a * ∏ c ∈ J.1.erase a, Ω' c :=
          (Finset.mul_prod_erase J.1 Ω' ha).symm
        rw [hprod, hΩ'_fac J a ha]; ring
      change kSign J.1 a * (omegaPoly α J.1ᶜ * g ⟨J.1.erase a, by rw [Finset.card_erase_of_mem ha, J.2]; omega⟩).eval (α a) * (α a) ^ k.1 =
        (QJ.1.eval (α a) / (Polynomial.derivative (omegaPoly α J.1)).eval (α a)) * (α a) ^ k.1
      rw [Polynomial.eval_mul, hQJ_eval]
      have hd := omegaPoly_deriv_eval_ne_zero hα J.1 ha
      field_simp [hd]
  let bwdLin : dualSpace p u v α →ₗ[ℂ]
      LinearMap.ker (koszulFlat p (jetTensor q 1 (p + 1 + u) α ![p + 1, u] hb)).mulVecLin :=
    { toFun := fun x => ⟨bwdFun x, hbwd_mem x⟩
      map_add' := fun x y => Subtype.ext (funext fun ⟨I, m⟩ => by
        dsimp only [bwdFun, Prod.fst_add, Pi.add_apply, Submodule.coe_add, Submodule.coe_smul_of_tower]
        rw [smul_add, mul_add, Polynomial.coeff_add])
      map_smul' := fun c x => Subtype.ext (funext fun ⟨I, m⟩ => by
        dsimp only [bwdFun, Prod.smul_fst, Pi.smul_apply, SetLike.val_smul, RingHom.id_apply]
        rw [smul_comm, mul_smul_comm, Polynomial.coeff_smul, smul_eq_mul]) }
  have hbwd_bij : Function.Bijective bwdLin := by
    constructor
    · change Function.Injective (bwdLin : _ →ₗ[ℂ] _)
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hgx : ∀ I : SubFin q p, x.1.1 I = 0 := by
        intro I
        have hp0 : polyOfVec (fun m => bwdFun x (I, m)) = 0 := by
          unfold polyOfVec
          refine Finset.sum_eq_zero fun m _ => ?_
          have hm0 : bwdFun x (I, m) = 0 := congrFun (congrArg Subtype.val hx) (I, m)
          dsimp only
          rw [hm0, map_zero, zero_mul]
        rw [hbwd_poly x I] at hp0
        have h1 := (mul_eq_zero.mp hp0).resolve_left (omegaPoly_ne_zero α I.1ᶜ)
        have hprod_ne : (∏ c ∈ I.1, Ω' c) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => hΩ'_ne c
        exact Subtype.ext ((smul_eq_zero.mp h1).resolve_left hprod_ne)
      have hQx : ∀ J : SubFin q (p + 1), x.1.2 J = 0 := by
        intro J
        apply Subtype.ext
        refine poly_eq_zero_of_mem_degreeLT_roots hα J.1 (by rw [J.2]; omega) (x.1.2 J).2 fun a ha => ?_
        have hna : a ∉ J.1.erase a := Finset.notMem_erase a J.1
        have hJeq : (⟨insert a (J.1.erase a), by rw [Finset.card_insert_of_notMem hna, Finset.card_erase_of_mem ha, J.2]; omega⟩ :
            SubFin q (p + 1)) = J := Subtype.ext (Finset.insert_erase ha)
        have he := x.2 ⟨J.1.erase a, by rw [Finset.card_erase_of_mem ha, J.2]; omega⟩ a hna
        rw [hJeq, hgx] at he
        simpa using he.symm
      exact Subtype.ext (Prod.ext (funext hgx) (funext hQx))
    · intro w
      obtain ⟨x, hx⟩ := hfwd_pair w
      refine ⟨x, Subtype.ext (funext fun ⟨I, m⟩ => ?_)⟩
      have hpeq : polyOfVec (fun t => bwdFun x (I, t)) = polyOfVec (fun t => w.1 (I, t)) := by
        rw [hbwd_poly x I, hx I]
      exact congrArg (fun u => u) (congrFun ((poly_to_coeff_equiv (p + 1 + u)).injective
        (Subtype.ext hpeq)) m)
  exact (LinearEquiv.ofBijective bwdLin hbwd_bij).symm

/-- **Theorem 3.4 (Complementary `1`-jet duality).** -/
theorem theorem_3_4_one_jet_duality {p b₁ : ℕ} (hp : 1 ≤ p) (hb₁_lo : 1 ≤ b₁) (hb₁_hi : b₁ ≤ p)
    {α : Fin (2 * p + 1) → ℂ} (hα : Function.Injective α) :
    Module.finrank ℂ (LinearMap.ker (koszulFlat p
      (jetTensor (2 * p + 1) 1 (p + 1 + b₁) α ![p + 1, b₁] (by simp [Fin.sum_univ_two]))).mulVecLin) =
    Module.finrank ℂ (LinearMap.ker (koszulFlat p
      (jetTensor (2 * p + 1) 1 (p + 1 + (p + 1 - b₁)) α ![p + 1, p + 1 - b₁]
        (by simp [Fin.sum_univ_two]))).mulVecLin) := by
  let q := 2 * p + 1
  let d₁ := p + 1 - b₁
  have hd₁_lo : 1 ≤ d₁ := by omega
  have hd₁_hi : d₁ ≤ p := by omega
  have hsym : p + 1 - d₁ = b₁ := by omega
  have e1 := kerEquivDualSpace hp hb₁_lo hb₁_hi hα
  have e2 := kerEquivDualSpace hp hd₁_lo hd₁_hi hα
  rw [LinearEquiv.finrank_eq e1, LinearEquiv.finrank_eq e2]
  -- Define the duality involution `Ψ : V(u, v) → V(v, u)` for any `(u, v)`.
  let psiFun (u v : ℕ) (x : dualSpace p u v α) : dualSpace p v u α :=
    ⟨(fun I' => (-1 : ℂ) ^ (∑ c ∈ I'.1, c.1) • x.1.2 ⟨I'.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, I'.2]; omega⟩,
      fun J' => (-1 : ℂ) ^ (∑ c ∈ J'.1, c.1) • x.1.1 ⟨J'.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, J'.2]; omega⟩),
     fun I' a ha => by
       let J' : SubFin q (p + 1) := ⟨insert a I'.1, by rw [Finset.card_insert_of_notMem ha, I'.2]⟩
       let I : SubFin q p := ⟨J'.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, J'.2]; omega⟩
       let J : SubFin q (p + 1) := ⟨I'.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, I'.2]; change 2 * p + 1 - p = p + 1; omega⟩
       have haI : a ∉ I.1 := by simp [I, J']
       have hJeq : (⟨insert a I.1, by rw [Finset.card_insert_of_notMem haI, I.2]⟩ : SubFin q (p + 1)) = J := by
         apply Subtype.ext; ext y
         simp only [I, J, J', Finset.mem_insert, Finset.mem_compl]
         by_cases hy : y = a <;> simp [hy, ha]
       have hpair := x.2 I a haI
       rw [hJeq] at hpair
       have hsgn_mul : kSign I'.1 a * kSign I.1 a = (-1 : ℂ) ^ a.1 := by
         simp only [kSign, ← pow_add]
         have hdisj : Disjoint (I'.1.filter fun z => z < a) (I.1.filter fun z => z < a) :=
           Finset.disjoint_left.mpr fun z hz1 hz2 => by
             simp only [I, J', Finset.mem_filter, Finset.mem_compl, Finset.mem_insert] at hz1 hz2
             exact hz2.1 (Or.inr hz1.1)
         have hun : (I'.1.filter fun z => z < a) ∪ (I.1.filter fun z => z < a) =
             univ.filter fun z : Fin q => z < a := by
           ext z; simp only [I, J', Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
             true_and, Finset.mem_compl, Finset.mem_insert]
           constructor
           · rintro (⟨_, hlt⟩ | ⟨_, hlt⟩) <;> exact hlt
           · intro hlt; by_cases hz : z ∈ I'.1
             · exact Or.inl ⟨hz, hlt⟩
             · exact Or.inr ⟨by push_neg; exact ⟨ne_of_lt hlt, hz⟩, hlt⟩
         rw [← Finset.card_union_of_disjoint hdisj, hun]
         congr 1
         have hcard : (univ.filter fun z : Fin q => z < a).card = a.1 := by
           have : (univ.filter fun z : Fin q => z < a) =
               (Finset.range a.1).attach.image fun t => ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩ := by
             ext z; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_range]
             exact ⟨fun h => ⟨z.1, h, Fin.ext rfl⟩, fun ⟨t, ht, he⟩ => he ▸ ht⟩
           rw [this, Finset.card_image_of_injective _ (fun u v h => Subtype.ext (congrArg Fin.val h)),
             Finset.card_attach, Finset.card_range]
         exact hcard
       simp only [SetLike.val_smul, Polynomial.eval_smul, smul_eq_mul]
       rw [show kSign I'.1 a * ((-1 : ℂ) ^ (∑ c ∈ I'.1, c.1) * (x.1.2 J).1.eval (α a)) =
         kSign I'.1 a * (-1 : ℂ) ^ (∑ c ∈ I'.1, c.1) * (kSign I.1 a * (x.1.1 I).1.eval (α a)) by
           rw [hpair]; ring]
       rw [show kSign I'.1 a * (-1 : ℂ) ^ (∑ c ∈ I'.1, c.1) * (kSign I.1 a * (x.1.1 I).1.eval (α a)) =
         (kSign I'.1 a * kSign I.1 a) * (-1 : ℂ) ^ (∑ c ∈ I'.1, c.1) * (x.1.1 I).1.eval (α a) by ring,
         hsgn_mul, ← pow_add, Finset.sum_insert ha]⟩
  have hsum_all : (-1 : ℂ) ^ (∑ c : Fin q, c.1) = (-1 : ℂ) ^ p := by
    have htot : ∑ c : Fin q, c.1 = p * (2 * p + 1) := by
      have := Finset.sum_range_id (2 * p + 1)
      have hfin : ∑ c : Fin (2 * p + 1), c.1 = ∑ t ∈ Finset.range (2 * p + 1), t :=
        Fin.sum_univ_eq_sum_range id (2 * p + 1)
      rw [hfin, this, Nat.add_sub_cancel]
      have : (2 * p + 1) * (2 * p) = 2 * (p * (2 * p + 1)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [htot, mul_comm, pow_mul, show (-1 : ℂ) ^ (2 * p + 1) = -1 by
      rw [pow_add, pow_mul]; norm_num]
  let psiLin (u v : ℕ) : dualSpace p u v α →ₗ[ℂ] dualSpace p v u α :=
    { toFun := psiFun u v
      map_add' := fun _ _ => Subtype.ext (Prod.ext
        (funext fun _ => by simp [psiFun, smul_add]) (funext fun _ => by simp [psiFun, smul_add]))
      map_smul' := fun _ _ => Subtype.ext (Prod.ext
        (funext fun _ => Subtype.ext (by dsimp only [psiFun, Prod.smul_fst, Pi.smul_apply, SetLike.val_smul]; exact smul_comm _ _ _))
        (funext fun _ => Subtype.ext (by dsimp only [psiFun, Prod.smul_snd, Pi.smul_apply, SetLike.val_smul]; exact smul_comm _ _ _))) }
  have hsq : ∀ (u v : ℕ) (x : dualSpace p u v α),
      psiLin v u (psiLin u v x) = (-1 : ℂ) ^ p • x := by
    intro u v x
    apply Subtype.ext; refine Prod.ext (funext fun I => ?_) (funext fun J => ?_)
    · simp only [psiLin, psiFun, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul,
        smul_smul, ← pow_add, compl_compl]
      have : (∑ c ∈ I.1, c.1) + ∑ c ∈ I.1ᶜ, c.1 = ∑ c : Fin q, c.1 :=
        Finset.sum_add_sum_compl I.1 _
      rw [this, hsum_all]; rfl
    · simp only [psiLin, psiFun, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul,
        smul_smul, ← pow_add, compl_compl]
      have : (∑ c ∈ J.1, c.1) + ∑ c ∈ J.1ᶜ, c.1 = ∑ c : Fin q, c.1 :=
        Finset.sum_add_sum_compl J.1 _
      rw [this, hsum_all]; rfl
  let psiEquiv : dualSpace p b₁ d₁ α ≃ₗ[ℂ] dualSpace p d₁ b₁ α :=
    LinearEquiv.ofLinear (psiLin b₁ d₁) ((-1 : ℂ) ^ p • psiLin d₁ b₁)
      (LinearMap.ext fun y => by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hsq, smul_smul,
          ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, LinearMap.id_apply])
      (LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, hsq, smul_smul,
          ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, LinearMap.id_apply])
  have hdim := LinearEquiv.finrank_eq psiEquiv
  change Module.finrank ℂ (dualSpace p b₁ d₁ α) = Module.finrank ℂ (dualSpace p d₁ (p + 1 - d₁) α)
  rw [hsym]
  exact hdim

/-! ## Section 6: Corollary 3.5 (`S_{q,1}` Invertibility, Frobenius Threshold, `q = 3, 5, 7`, `q = 13`) -/

/-- Truncated `1`-jet block `S_{2p+1, 1} ∈ ℂ^{2p+1} ⊗ ℂ^{p+2} ⊗ ℂ^{p+2}` with nodes `1, ..., 2p + 1`. -/
def lovitzSq1 (p : ℕ) : Tensor3 (2 * p + 1) (p + 2) (p + 2) :=
  jetTensor (2 * p + 1) 1 (p + 2) (fun a => ((a.1 + 1 : ℕ) : ℂ)) ![p + 1, 1]
    (by simp [Fin.sum_univ_two])

/-- **Corollary 3.5(1a): `𝒦_p(S_{2p+1, 1})` has trivial kernel and full rank for every odd `q = 2p+1 ≥ 3`.** -/
theorem lovitzSq1_inj {p : ℕ} (hp : 1 ≤ p)
    (w : SubFin (2 * p + 1) p × Fin (p + 2) → ℂ)
    (hw : (koszulFlat p (lovitzSq1 p)).mulVec w = 0) : w = 0 := by
  have hα : Function.Injective (fun a : Fin (2 * p + 1) => ((a.1 + 1 : ℕ) : ℂ)) :=
    fun a b h => Fin.ext (by have := Nat.cast_injective (R := ℂ) h; omega)
  have hdual := theorem_3_4_one_jet_duality hp (le_refl 1) hp hα
  have hshift := theorem_3_3_part3_ker_shift (p := p) (r := 1) (n := 2 * p + 1)
    (fun a : Fin (2 * p + 1) => (a.1 : ℂ)) ![p + 1, p]
    (by simp [Fin.sum_univ_two]; omega) 1
  have hnodes : (fun a : Fin (2 * p + 1) => (a.1 : ℂ) + 1) =
      fun a : Fin (2 * p + 1) => ((a.1 + 1 : ℕ) : ℂ) := by funext a; push_cast; rfl
  have hker_S : Module.finrank ℂ (LinearMap.ker (koszulFlat p (lovitzS p)).mulVecLin) = 0 := by
    rw [show LinearMap.ker (koszulFlat p (lovitzS p)).mulVecLin = ⊥ from
      (Submodule.eq_bot_iff _).mpr fun v hv => lovitz_theorem52 p v hv, finrank_bot]
  have hcongr : ∀ {n₁ n₂ : ℕ} (_ : n₁ = n₂) {b₁ b₂ : Fin 2 → ℕ} (_ : b₁ = b₂)
      (hb₁ : ∑ i, b₁ i = n₁) (hb₂ : ∑ i, b₂ i = n₂)
      {α₁ α₂ : Fin (2 * p + 1) → ℂ} (_ : α₁ = α₂),
      Module.finrank ℂ (LinearMap.ker (koszulFlat p (jetTensor (2 * p + 1) 1 n₁ α₁ b₁ hb₁)).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (koszulFlat p (jetTensor (2 * p + 1) 1 n₂ α₂ b₂ hb₂)).mulVecLin) := by
    rintro _ _ rfl _ _ rfl _ _ _ _ rfl; rfl
  have hker_Sq1 : Module.finrank ℂ (LinearMap.ker (koszulFlat p (lovitzSq1 p)).mulVecLin) = 0 := by
    have hL := hcongr (show p + 2 = p + 1 + 1 by omega) (b₁ := ![p + 1, 1]) (b₂ := ![p + 1, 1]) rfl
      (by simp [Fin.sum_univ_two]) (by simp [Fin.sum_univ_two])
      (α₁ := fun a => ((a.1 + 1 : ℕ) : ℂ)) (α₂ := fun a => ((a.1 + 1 : ℕ) : ℂ)) rfl
    have hR := hcongr (show p + 1 + (p + 1 - 1) = 2 * p + 1 by omega)
      (show (![p + 1, p + 1 - 1] : Fin 2 → ℕ) = ![p + 1, p] by
        funext i; fin_cases i <;> simp [show p + 1 - 1 = p by omega])
      (by simp [Fin.sum_univ_two]) (by simp [Fin.sum_univ_two]; omega) hnodes.symm
    exact hL.trans (hdual.trans (hR.trans (hshift.trans (by rw [jetTensor_eq_lovitzS p, hker_S]))))
  have hbot : LinearMap.ker (koszulFlat p (lovitzSq1 p)).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hker_Sq1
  exact (Submodule.eq_bot_iff _).mp hbot w hw

theorem lovitzSq1_rank {p : ℕ} (hp : 1 ≤ p) :
    (p + 2) * Nat.choose (2 * p + 1) p ≤ (koszulFlat p (lovitzSq1 p)).rank := by
  rw [rank_eq_card_of_mulVec_inj' _ (lovitzSq1_inj hp), Fintype.card_prod,
    card_subFin', Fintype.card_fin, mul_comm]

/-- **Corollary 3.5(1b): border-rank lower bound on `S_{2p+1, 1}`.** -/
theorem corollary_3_5_part1_brk {p : ℕ} (hp : 1 ≤ p) :
    ∀ r : ℕ, borderRankLe r (lovitzSq1 p) →
      (⌈2 * ((2 * p + 1 : ℕ) : ℝ) / (((2 * p + 1 : ℕ) : ℝ) + 1) * ((p + 2 : ℕ) : ℝ)⌉ : ℤ) ≤ r := by
  intro r hr
  have hk := koszul_borderRank_bound (by omega : 1 ≤ 2 * p + 1) (by omega : p < 2 * p + 1) hr
  have hfull := lovitzSq1_rank hp
  have hle : (p + 2) * Nat.choose (2 * p + 1) p ≤ r * Nat.choose (2 * p) p := by
    have : 2 * p + 1 - 1 = 2 * p := by omega
    rw [this] at hk; omega
  have hρ_pos : (0 : ℝ) < (Nat.choose (2 * p) p : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hpot := koszul_potency_odd p (p + 2)
  have hdiv : ((p + 2 : ℕ) : ℝ) * (Nat.choose (2 * p + 1) p : ℝ) / (Nat.choose (2 * p) p : ℝ) ≤ (r : ℝ) := by
    rw [div_le_iff₀ hρ_pos]; exact_mod_cast hle
  have hcast : 2 * ((2 * p + 1 : ℕ) : ℝ) / (((2 * p + 1 : ℕ) : ℝ) + 1) * ((p + 2 : ℕ) : ℝ) ≤ (r : ℝ) := by
    push_cast at hpot hdiv ⊢; linarith
  exact Int.ceil_le.mpr hcast

/-- Full-rank three-generator semigroup assembly on `S_p = ℤ_{≥0}(p+1) + ℤ_{≥0}(p+2) + ℤ_{≥0}(2p+1)`. -/
lemma koszul_three_gen_semigroup_full_rank {p : ℕ} (hp : 1 ≤ p) (α β γ : ℕ) :
    ∃ T : Tensor3 (2 * p + 1) (α * (p + 1) + β * (p + 2) + γ * (2 * p + 1))
        (α * (p + 1) + β * (p + 2) + γ * (2 * p + 1)),
      (α * (p + 1) + β * (p + 2) + γ * (2 * p + 1)) * Nat.choose (2 * p + 1) p ≤
        (koszulFlat p T).rank := by
  have hrep : ∀ {m : ℕ} (A : Tensor3 (2 * p + 1) m m),
      m * Nat.choose (2 * p + 1) p ≤ (koszulFlat p A).rank →
      ∀ t : ℕ, ∃ B : Tensor3 (2 * p + 1) (t * m) (t * m),
        (t * m) * Nat.choose (2 * p + 1) p ≤ (koszulFlat p B).rank := by
    intro m A hA t
    induction t with
    | zero => exact ⟨fun _ i _ => Fin.elim0 (Fin.cast (Nat.zero_mul m) i), by simp⟩
    | succ t ih =>
      obtain ⟨B, hB⟩ := ih
      have heq : (t + 1) * m = t * m + m := by ring
      refine ⟨fun i j k => sharedADirectSum B A i (Fin.cast heq j) (Fin.cast heq k), ?_⟩
      have h1 := koszul_sharedADirectSum_rank (p := p) B A
      let e1 : SubFin (2 * p + 1) (p + 1) × Fin (t * m + m) ↪
          SubFin (2 * p + 1) (p + 1) × Fin ((t + 1) * m) :=
        (Equiv.prodCongrRight fun _ => finCongr heq.symm).toEmbedding
      let e2 : SubFin (2 * p + 1) p × Fin (t * m + m) ↪
          SubFin (2 * p + 1) p × Fin ((t + 1) * m) :=
        (Equiv.prodCongrRight fun _ => finCongr heq.symm).toEmbedding
      have h2 := rank_submatrix_le_any
        (koszulFlat p (fun i j k => sharedADirectSum B A i (Fin.cast heq j) (Fin.cast heq k))) e1 e2
      have hmat : koszulFlat p (sharedADirectSum B A) =
          (koszulFlat p (fun i j k => sharedADirectSum B A i (Fin.cast heq j) (Fin.cast heq k))).submatrix
            e1 e2 := by ext ⟨I, j⟩ ⟨J, k⟩; simp [koszulFlat, e1, e2]
      rw [← hmat] at h2
      have h3 : (t + 1) * m * Nat.choose (2 * p + 1) p =
          t * m * Nat.choose (2 * p + 1) p + m * Nat.choose (2 * p + 1) p := by ring
      omega
  obtain ⟨TA, hTA⟩ := hrep (lovitzUq p) (lovitzUq_rank p) α
  obtain ⟨TB, hTB⟩ := hrep (lovitzSq1 p) (lovitzSq1_rank hp) β
  obtain ⟨TC, hTC⟩ := hrep (lovitzS p) (lovitz_theorem52_rank p) γ
  refine ⟨sharedADirectSum (sharedADirectSum TA TB) TC, ?_⟩
  have h1 := koszul_sharedADirectSum_rank (p := p) TA TB
  have h2 := koszul_sharedADirectSum_rank (p := p) (sharedADirectSum TA TB) TC
  have h3 : (α * (p + 1) + β * (p + 2) + γ * (2 * p + 1)) * Nat.choose (2 * p + 1) p =
      α * (p + 1) * Nat.choose (2 * p + 1) p + β * (p + 2) * Nat.choose (2 * p + 1) p +
        γ * (2 * p + 1) * Nat.choose (2 * p + 1) p := by ring
  omega

/-- Helper: full Koszul rank for any `T : Tensor3 (2p+1) n n` (`n ≥ 2p+1`) gives exact `optimalPotency`. -/
lemma optimalPotency_eq_of_full_koszul {p n : ℕ} (hqn : 2 * p + 1 ≤ n)
    (T : Tensor3 (2 * p + 1) n n)
    (hT : n * Nat.choose (2 * p + 1) p ≤ (koszulFlat p T).rank) :
    optimalPotency (2 * p + 1) n n =
      2 * ((2 * p + 1 : ℕ) : ℝ) / (((2 * p + 1 : ℕ) : ℝ) + 1) * n := by
  refine le_antisymm (theorem_1_1_part2.1 (by omega) hqn).1 ?_
  let L : Fin (2 * p + 1) → Fin n → Fin n →
      Matrix (SubFin (2 * p + 1) (p + 1) × Fin n) (SubFin (2 * p + 1) p × Fin n) ℂ :=
    fun a b c ⟨J, c'⟩ ⟨I, b'⟩ =>
      if b = b' ∧ c = c' ∧ a ∉ I.1 ∧ insert a I.1 = J.1 then
        (-1 : ℂ) ^ (I.1.filter fun x => x < a).card
      else 0
  have hev : ∀ S : Tensor3 (2 * p + 1) n n,
      (∑ i, ∑ j, ∑ k, S i j k • L i j k) = koszulFlat p S := by
    intro S; ext ⟨J, c'⟩ ⟨I, b'⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, L, koszulFlat]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b' (fun j _ hj => by simp [hj]) (fun h => absurd (mem_univ _) h),
      Finset.sum_eq_single c' (fun k _ hk => by simp [hk]) (fun h => absurd (mem_univ _) h)]
    simp only [true_and, mul_ite, mul_zero]; split_ifs <;> ring
  let e1 : Fin (Fintype.card (SubFin (2 * p + 1) (p + 1) × Fin n)) ≃
      SubFin (2 * p + 1) (p + 1) × Fin n := (Fintype.equivFin _).symm
  let e2 : Fin (Fintype.card (SubFin (2 * p + 1) p × Fin n)) ≃
      SubFin (2 * p + 1) p × Fin n := (Fintype.equivFin _).symm
  let L' : Fin (2 * p + 1) → Fin n → Fin n →
      Matrix (Fin (Fintype.card (SubFin (2 * p + 1) (p + 1) × Fin n)))
             (Fin (Fintype.card (SubFin (2 * p + 1) p × Fin n))) ℂ :=
    fun i j k => (L i j k).submatrix e1 e2
  have hrk_sub : ∀ M : Matrix (SubFin (2 * p + 1) (p + 1) × Fin n)
      (SubFin (2 * p + 1) p × Fin n) ℂ, (M.submatrix e1 e2).rank = M.rank := fun M => by
    have hle1 := rank_submatrix_le_any M e1 e2
    have hle2 := rank_submatrix_le_any (M.submatrix e1 e2) e1.symm e2.symm
    have heq : (M.submatrix e1 e2).submatrix e1.symm e2.symm = M := by ext i j; simp
    rw [heq] at hle2; omega
  have hev' : ∀ S, evalLinFlat L' S = (koszulFlat p S).submatrix e1 e2 := fun S => by
    ext x y; have := congrFun (congrFun (hev S) (e1 x)) (e2 y)
    simpa [evalLinFlat, L', Matrix.sum_apply] using this
  have hρ_pos : 1 ≤ Nat.choose (2 * p) p := Nat.choose_pos (by omega)
  have hge := rank_div_rho_le_optimalPotency (by omega) hqn le_rfl L' T hρ_pos fun x y z => by
    rw [hev' (rankOne x y z), hrk_sub]
    simpa using koszul_rankOne_le (by omega) p (by omega) x y z
  rw [hev' T, hrk_sub] at hge
  have hnum : ((n * Nat.choose (2 * p + 1) p : ℕ) : ℝ) / (Nat.choose (2 * p) p : ℝ) ≤
      ((koszulFlat p T).rank : ℝ) / (Nat.choose (2 * p) p : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hT) (by positivity)
  have hpot := koszul_potency_odd p n
  push_cast at hnum ⊢; linarith

/-- **Upgraded Theorem 1.1(2) (`S_p = ℤ_{≥0}(p+1) + ℤ_{≥0}(p+2) + ℤ_{≥0}(2p+1)`).** -/
theorem theorem_1_1_part2_v2 {p n : ℕ} (hp : 1 ≤ p) (hqn : 2 * p + 1 ≤ n)
    (hmem : ∃ α β γ : ℕ, n = α * (p + 1) + β * (p + 2) + γ * (2 * p + 1)) :
    optimalPotency (2 * p + 1) n n =
      2 * ((2 * p + 1 : ℕ) : ℝ) / (((2 * p + 1 : ℕ) : ℝ) + 1) * n := by
  rcases hmem with ⟨α, β, γ, rfl⟩
  obtain ⟨T, hT⟩ := koszul_three_gen_semigroup_full_rank hp α β γ
  exact optimalPotency_eq_of_full_koszul hqn T hT

/-- Exact interval characterization of `S_p = ℤ_{≥0}(p+1) + ℤ_{≥0}(p+2) + ℤ_{≥0}(2p+1)`. -/
lemma semigroup3_iff_intervals (p n : ℕ) :
    (∃ α β γ : ℕ, n = α * (p + 1) + β * (p + 2) + γ * (2 * p + 1)) ↔
      ∃ t : ℕ, t * (p + 1) - t / 2 ≤ n ∧ n ≤ t * (p + 1) + t := by
  constructor
  · rintro ⟨α, β, γ, rfl⟩
    have hmul : (α + β + 2 * γ) * (p + 1) = α * (p + 1) + β * (p + 1) + 2 * γ * (p + 1) := by ring
    have h2g : 2 * γ * (p + 1) = γ * (2 * p + 1) + γ := by ring
    have hb : β * (p + 2) = β * (p + 1) + β := by ring
    exact ⟨α + β + 2 * γ, by omega, by omega⟩
  · rintro ⟨t, hlo, hhi⟩
    by_cases hge : t * (p + 1) ≤ n
    · set d := n - t * (p + 1)
      have hd : d ≤ t := by omega
      have hlin : (t - d) * (p + 1) + d * (p + 2) + 0 * (2 * p + 1) = t * (p + 1) + d := by
        zify [hd]; ring
      exact ⟨t - d, d, 0, by omega⟩
    · set d := t * (p + 1) - n
      have hd : 2 * d ≤ t := by omega
      have hdn : d ≤ t * (p + 1) := by omega
      have hlin : (t - 2 * d) * (p + 1) + 0 * (p + 2) + d * (2 * p + 1) = t * (p + 1) - d := by
        zify [hd, hdn]; ring
      exact ⟨t - 2 * d, 0, d, by omega⟩

/-- **Corollary 3.5(2) (Exact Frobenius number `F(p+1, p+2, 2p+1)` and unconditional `q = 3, 5, 7`).** -/
theorem corollary_3_5_part2 {p : ℕ} (hp : 1 ≤ p) :
    let m := (2 * p + 1) / 3
    let F := m * (p + 1) - m / 2 - 1
    (∀ n : ℕ, F + 1 ≤ n → ∃ α β γ : ℕ, n = α * (p + 1) + β * (p + 2) + γ * (2 * p + 1)) ∧
    (¬ ∃ α β γ : ℕ, F = α * (p + 1) + β * (p + 2) + γ * (2 * p + 1)) ∧
    (∀ n : ℕ, max (2 * p + 1) (F + 1) ≤ n →
      optimalPotency (2 * p + 1) n n =
        2 * ((2 * p + 1 : ℕ) : ℝ) / (((2 * p + 1 : ℕ) : ℝ) + 1) * n) := by
  intro m F
  have hm_ge : 1 ≤ m := by omega
  have hcover : ∀ n : ℕ, m * (p + 1) - m / 2 ≤ n →
      ∃ t : ℕ, t * (p + 1) - t / 2 ≤ n ∧ n ≤ t * (p + 1) + t := by
    intro n hn
    have hstep : ∀ k : ℕ, ∀ x : ℕ, m * (p + 1) - m / 2 ≤ x → x ≤ (m + k) * (p + 1) + (m + k) →
        ∃ t : ℕ, t * (p + 1) - t / 2 ≤ x ∧ x ≤ t * (p + 1) + t := by
      intro k
      induction k with
      | zero => intro x h1 h2; exact ⟨m, by simpa using h1, by simpa using h2⟩
      | succ k ih =>
        intro x h1 h2
        by_cases hprev : x ≤ (m + k) * (p + 1) + (m + k)
        · exact ih x h1 hprev
        · refine ⟨m + (k + 1), ?_, h2⟩
          have hgap : (m + k + 1) * (p + 1) - (m + k + 1) / 2 ≤ (m + k) * (p + 1) + (m + k) + 1 := by
            have h1 : (m + k + 1) * (p + 1) = (m + k) * (p + 1) + (p + 1) := by ring
            have h3 : 2 * p ≤ 3 * (m + k) + 1 := by omega
            omega
          have : m + (k + 1) = m + k + 1 := by omega
          rw [this]; omega
    exact hstep n n hn (by nlinarith)
  have hF_pos : 1 ≤ m * (p + 1) - m / 2 := by
    have hmul : 2 * m ≤ m * (p + 1) := by nlinarith
    omega
  have hmem_all : ∀ n : ℕ, F + 1 ≤ n →
      ∃ α β γ : ℕ, n = α * (p + 1) + β * (p + 2) + γ * (2 * p + 1) := fun n hn =>
    (semigroup3_iff_intervals p n).mpr (hcover n (by omega))
  have hnot_F : ¬ ∃ α β γ : ℕ, F = α * (p + 1) + β * (p + 2) + γ * (2 * p + 1) := by
    rw [semigroup3_iff_intervals]
    rintro ⟨t, hlo, hhi⟩
    by_cases htm : m ≤ t
    · have hmono : m * (p + 1) - m / 2 ≤ t * (p + 1) - t / 2 := by
        have h1 : t * (p + 1) = m * (p + 1) + (t - m) * (p + 1) := by zify [htm]; ring
        have h2 : t - m ≤ (t - m) * (p + 1) := by nlinarith
        omega
      omega
    · have htl : t ≤ m - 1 := by omega
      have hmax : t * (p + 1) + t ≤ (m - 1) * (p + 1) + (m - 1) := by nlinarith
      have hgap : (m - 1) * (p + 1) + (m - 1) < F := by
        have h1 : m * (p + 1) = (m - 1) * (p + 1) + (p + 1) := by zify [hm_ge]; ring
        have h3m : 3 * m ≤ 2 * p + 1 := by omega
        omega
      omega
  exact ⟨hmem_all, hnot_F, fun n hn =>
    theorem_1_1_part2_v2 hp (le_trans (le_max_left _ _) hn)
      (hmem_all n (le_trans (le_max_right _ _) hn))⟩

/-- Unconditional exact closure of `q ∈ {3, 5, 7}` for all `n ≥ q`. -/
theorem corollary_3_5_small_odd :
    (∀ n : ℕ, 3 ≤ n → optimalPotency 3 n n = 3 / 2 * n) ∧
    (∀ n : ℕ, 5 ≤ n → optimalPotency 5 n n = 5 / 3 * n) ∧
    (∀ n : ℕ, 7 ≤ n → optimalPotency 7 n n = 7 / 4 * n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have := (corollary_3_5_part2 (p := 1) (by omega)).2.2 n (by omega)
    norm_num at this; exact this
  · intro n hn
    have := (corollary_3_5_part2 (p := 2) (by omega)).2.2 n (by omega)
    norm_num at this; exact this
  · intro n hn
    have := (corollary_3_5_part2 (p := 3) (by omega)).2.2 n (by omega)
    norm_num at this; exact this

/-- **Corollary 3.5(3): adjoining `{2p+5, ..., 3p+1}` closes all `n ≥ 2p+1` for `p ≥ 4`.** -/
theorem corollary_3_5_part3 {p : ℕ} (hp : 4 ≤ p)
    (hgaps : ∀ d : ℕ, 2 * p + 5 ≤ d → d ≤ 3 * p + 1 →
      ∃ T : Tensor3 (2 * p + 1) d d, d * Nat.choose (2 * p + 1) p ≤ (koszulFlat p T).rank) :
    ∀ n : ℕ, 2 * p + 1 ≤ n →
      optimalPotency (2 * p + 1) n n =
        2 * ((2 * p + 1 : ℕ) : ℝ) / (((2 * p + 1 : ℕ) : ℝ) + 1) * n := by
  have hbase : ∀ d : ℕ, 2 * p + 1 ≤ d → d ≤ 3 * p + 6 →
      ∃ T : Tensor3 (2 * p + 1) d d, d * Nat.choose (2 * p + 1) p ≤ (koszulFlat p T).rank := by
    intro d hlo hhi
    by_cases h1 : d ≤ 2 * p + 4
    · have hmem : ∃ α β γ : ℕ, d = α * (p + 1) + β * (p + 2) + γ * (2 * p + 1) :=
        (semigroup3_iff_intervals p d).mpr ⟨2, by omega, by omega⟩
      rcases hmem with ⟨α, β, γ, rfl⟩
      exact koszul_three_gen_semigroup_full_rank (by omega) α β γ
    · by_cases h2 : d ≤ 3 * p + 1
      · exact hgaps d (by omega) h2
      · have hmem : ∃ α β γ : ℕ, d = α * (p + 1) + β * (p + 2) + γ * (2 * p + 1) :=
          (semigroup3_iff_intervals p d).mpr ⟨3, by omega, by omega⟩
        rcases hmem with ⟨α, β, γ, rfl⟩
        exact koszul_three_gen_semigroup_full_rank (by omega) α β γ
  intro n hn
  have hex : ∃ d k : ℕ, 2 * p + 1 ≤ d ∧ d ≤ 3 * p + 6 ∧ n = d + k * (p + 1) := by
    by_cases hle : n ≤ 3 * p + 6
    · exact ⟨n, 0, hn, hle, by omega⟩
    · let k := (n - (2 * p + 1)) / (p + 1)
      let d := n - k * (p + 1)
      have hrem : (n - (2 * p + 1)) % (p + 1) < p + 1 := Nat.mod_lt _ (by omega)
      have hdiv := Nat.div_add_mod (n - (2 * p + 1)) (p + 1)
      have hcomm : k * (p + 1) = (p + 1) * k := mul_comm _ _
      have hle_kn : k * (p + 1) ≤ n - (2 * p + 1) := by
        rw [hcomm]; exact Nat.mul_div_le (n - (2 * p + 1)) (p + 1)
      refine ⟨d, k, by omega, by rw [← hcomm] at hdiv; omega, by omega⟩
  rcases hex with ⟨d, k, hlo, hhi, rfl⟩
  obtain ⟨Td, hTd⟩ := hbase d hlo hhi
  -- Combine `Td` with `k` copies of `lovitzUq p`.
  have hbuild : ∀ t : ℕ, ∃ T' : Tensor3 (2 * p + 1) (d + t * (p + 1)) (d + t * (p + 1)),
      (d + t * (p + 1)) * Nat.choose (2 * p + 1) p ≤ (koszulFlat p T').rank := by
    intro t
    induction t with
    | zero => rw [Nat.zero_mul, Nat.add_zero]; exact ⟨Td, hTd⟩
    | succ t ih =>
      obtain ⟨T, hT'⟩ := ih
      have heq : d + (t + 1) * (p + 1) = (d + t * (p + 1)) + (p + 1) := by ring
      refine ⟨fun i j l => sharedADirectSum T (lovitzUq p) i (Fin.cast heq j) (Fin.cast heq l), ?_⟩
      have h1 := koszul_sharedADirectSum_rank (p := p) T (lovitzUq p)
      have h2 := lovitzUq_rank p
      let e1 : SubFin (2 * p + 1) (p + 1) × Fin ((d + t * (p + 1)) + (p + 1)) ↪
          SubFin (2 * p + 1) (p + 1) × Fin (d + (t + 1) * (p + 1)) :=
        (Equiv.prodCongrRight fun _ => finCongr heq.symm).toEmbedding
      let e2 : SubFin (2 * p + 1) p × Fin ((d + t * (p + 1)) + (p + 1)) ↪
          SubFin (2 * p + 1) p × Fin (d + (t + 1) * (p + 1)) :=
        (Equiv.prodCongrRight fun _ => finCongr heq.symm).toEmbedding
      have h3 := rank_submatrix_le_any
        (koszulFlat p (fun i j l => sharedADirectSum T (lovitzUq p) i (Fin.cast heq j) (Fin.cast heq l))) e1 e2
      have hmat : koszulFlat p (sharedADirectSum T (lovitzUq p)) =
          (koszulFlat p (fun i j l => sharedADirectSum T (lovitzUq p) i (Fin.cast heq j) (Fin.cast heq l))).submatrix
            e1 e2 := by ext ⟨I, j⟩ ⟨J, l⟩; simp [koszulFlat, e1, e2]
      rw [← hmat] at h3
      have h4 : (d + (t + 1) * (p + 1)) * Nat.choose (2 * p + 1) p =
          (d + t * (p + 1)) * Nat.choose (2 * p + 1) p + (p + 1) * Nat.choose (2 * p + 1) p := by ring
      omega
  obtain ⟨Tn, hTn⟩ := hbuild k
  exact optimalPotency_eq_of_full_koszul hn Tn hTn

/-- **Corollary 3.5(3) specialized to `q = 13`: reduces all `n ≥ 13` to `{17, 18, 19}`.** -/
theorem corollary_3_5_q13_reduction
    (h17 : ∃ T : Tensor3 13 17 17, 17 * Nat.choose 13 6 ≤ (koszulFlat 6 T).rank)
    (h18 : ∃ T : Tensor3 13 18 18, 18 * Nat.choose 13 6 ≤ (koszulFlat 6 T).rank)
    (h19 : ∃ T : Tensor3 13 19 19, 19 * Nat.choose 13 6 ≤ (koszulFlat 6 T).rank) :
    ∀ n : ℕ, 13 ≤ n → optimalPotency 13 n n = 13 / 7 * n := by
  have h := corollary_3_5_part3 (p := 6) (by omega) fun d hlo hhi => by
    have hd : d = 17 ∨ d = 18 ∨ d = 19 := by omega
    rcases hd with rfl | rfl | rfl
    · exact h17
    · exact h18
    · exact h19
  intro n hn; have := h n hn; norm_num at this; exact this

/-! ## Section 7: Proposition 3.6 Structural Wrappers (Conciseness + `q = 9, 11` Closure) -/

def isBConcise {nA nB nC : ℕ} (T : Tensor3 nA nB nC) : Prop :=
  ∀ ψ : Fin nB → ℂ, (∀ i k, ∑ j : Fin nB, ψ j * T i j k = 0) → ψ = 0

def isCConcise {nA nB nC : ℕ} (T : Tensor3 nA nB nC) : Prop :=
  ∀ χ : Fin nC → ℂ, (∀ i j, ∑ k : Fin nC, χ k * T i j k = 0) → χ = 0

/-- Full-rank degree-`p` Koszul flattening for `q = 2p + 1, n ≥ 1` forces conciseness in all three factors. -/
theorem koszul_invertible_implies_concise {p n : ℕ} (hn : 1 ≤ n)
    (T : Tensor3 (2 * p + 1) n n)
    (hfull : n * Nat.choose (2 * p + 1) p ≤ (koszulFlat p T).rank) :
    isAConcise T ∧ isBConcise T ∧ isCConcise T := by
  classical
  let q := 2 * p + 1
  have hdom : Fintype.card (SubFin q p × Fin n) = n * Nat.choose q p := by
    rw [Fintype.card_prod, card_subFin', Fintype.card_fin, mul_comm]
  have hcod : Fintype.card (SubFin q (p + 1) × Fin n) = n * Nat.choose q p := by
    rw [Fintype.card_prod, card_subFin', Fintype.card_fin, choose_central_eq' p, mul_comm]
  have hker_bot : LinearMap.ker (koszulFlat p T).mulVecLin = ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (koszulFlat p T).mulVecLin
    change (koszulFlat p T).rank + _ = _ at hrn
    rw [Module.finrank_pi, hdom] at hrn
    exact Submodule.finrank_eq_zero.mp (by dsimp only [q] at hrn; omega)
  have hinj : ∀ w, (koszulFlat p T).mulVec w = 0 → w = 0 :=
    fun w hw => (Submodule.eq_bot_iff _).mp hker_bot w hw
  have hsurj : Function.Surjective (koszulFlat p T).mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_pi, Module.finrank_pi, hdom, hcod])).mp
      (LinearMap.ker_eq_bot.mp hker_bot)
  have htr_inj : ∀ y, (koszulFlat p T)ᵀ.mulVec y = 0 → y = 0 := by
    intro y hy
    funext idx
    obtain ⟨w, hw⟩ := hsurj (Pi.single idx 1)
    have hdp : dotProduct y ((koszulFlat p T).mulVec w) = dotProduct ((koszulFlat p T)ᵀ.mulVec y) w := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [show (koszulFlat p T).mulVec w = Pi.single idx 1 from hw, hy, zero_dotProduct] at hdp
    simpa [dotProduct, Pi.single_apply] using hdp
  refine ⟨?_, ?_, ?_⟩
  · -- `A`-conciseness: if `φ ≠ 0` kills `T`, replace row `i₀` of `1` with `φ`.
    intro φ hφ
    by_contra hne
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    change φ i₀ ≠ 0 at hi₀
    let M : Matrix (Fin q) (Fin q) ℂ := fun r c =>
      if r = i₀ then φ c else if c = r then 1 else 0
    have hM_det : M.det = φ i₀ := by
      rw [Matrix.det_succ_column _ i₀]
      rw [Finset.sum_eq_single i₀]
      · have hsub1 : M.submatrix i₀.succAbove i₀.succAbove = 1 := by
          ext r s
          simp only [Matrix.submatrix_apply, M, Matrix.one_apply,
            (Fin.succAbove_right_injective).eq_iff, eq_comm]
          rw [if_neg (Fin.succAbove_ne i₀ r).symm]
        rw [hsub1, Matrix.det_one, mul_one]
        have heven : (-1 : ℂ) ^ (i₀.1 + i₀.1) = 1 := by
          rw [← two_mul, pow_mul, neg_one_sq, one_pow]
        simp [M, heven]
      · intro r _ hne
        by_cases h : i₀ = r
        · exact absurd h.symm hne
        · simp [M, h, hne]
      · intro h; exact absurd (mem_univ i₀) h
    have hM_unit : IsUnit M.det := by rw [hM_det]; exact Ne.isUnit hi₀
    have hT0 : ∀ j k, mapA M T i₀ j k = 0 := fun j k => by
      simp only [mapA, M, ↓reduceIte]; exact hφ j k
    have hker_eq := finrank_ker_koszulFlat_mapA (p := p) M hM_unit T
    rw [hker_bot, finrank_bot] at hker_eq
    -- Restrict `koszulFlat p (mapA M T)` to `{I : i₀ ∉ I} × Fin n → {J : i₀ ∉ J} × Fin n`.
    let domS := {I : SubFin q p // i₀ ∉ I.1} × Fin n
    let codS := {J : SubFin q (p + 1) // i₀ ∉ J.1} × Fin n
    let U : Submodule ℂ (SubFin q p × Fin n → ℂ) :=
      { carrier := {w | ∀ I b, i₀ ∈ I.1 → w (I, b) = 0}
        add_mem' := fun h1 h2 I b h => by simp [h1 I b h, h2 I b h]
        zero_mem' := fun _ _ _ => rfl
        smul_mem' := fun _ _ h1 I b h => by simp [h1 I b h] }
    let Y : Submodule ℂ (SubFin q (p + 1) × Fin n → ℂ) :=
      { carrier := {y | ∀ J c, i₀ ∈ J.1 → y (J, c) = 0}
        add_mem' := fun h1 h2 J c h => by simp [h1 J c h, h2 J c h]
        zero_mem' := fun _ _ _ => rfl
        smul_mem' := fun _ _ h1 J c h => by simp [h1 J c h] }
    have hmaps : ∀ w ∈ U, (koszulFlat p (mapA M T)).mulVecLin w ∈ Y := by
      intro w hw J c h0J
      change (koszulFlat p (mapA M T)).mulVec w (J, c) = 0
      rw [koszulFlat_mulVec_apply']
      refine Finset.sum_eq_zero fun ⟨a, ha⟩ _ => ?_
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
      by_cases ha0 : a = i₀
      · subst ha0; rw [hT0 b c, zero_mul]
      · rw [hw _ b (Finset.mem_erase.mpr ⟨Ne.symm ha0, h0J⟩), mul_zero]
    let fRes : U →ₗ[ℂ] Y :=
      { toFun := fun w => ⟨(koszulFlat p (mapA M T)).mulVecLin w.1, hmaps w.1 w.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    have hcard_not0 : ∀ k : ℕ, Fintype.card {S : SubFin q k // i₀ ∉ S.1} = Nat.choose (2 * p) k := by
      intro k
      let e : {S : SubFin q k // i₀ ∉ S.1} ≃ Finset.powersetCard k (univ.erase i₀) :=
        { toFun := fun S => ⟨S.1.1, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_erase.mpr ⟨Finset.subset_univ _, S.2⟩, S.1.2⟩⟩
          invFun := fun S => ⟨⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩,
            (Finset.subset_erase.mp (Finset.mem_powersetCard.mp S.2).1).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp
    have hU_dim : Module.finrank ℂ U = Nat.choose (2 * p) p * n := by
      let eU : U ≃ₗ[ℂ] (domS → ℂ) :=
        { toFun := fun w x => w.1 (x.1.1, x.2)
          invFun := fun g => ⟨fun ⟨I, b⟩ => if h : i₀ ∉ I.1 then g (⟨I, h⟩, b) else 0,
            fun I b h => by simp [h]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun w => Subtype.ext (funext fun ⟨I, b⟩ => by
            by_cases h : i₀ ∉ I.1
            · simp [h]
            · push_neg at h; simp [h, w.2 I b h])
          right_inv := fun g => funext fun ⟨⟨I, h⟩, b⟩ => by simp [h] }
      rw [LinearEquiv.finrank_eq eU, Module.finrank_pi, Fintype.card_prod, hcard_not0 p, Fintype.card_fin]
    have hY_dim : Module.finrank ℂ Y = Nat.choose (2 * p) (p + 1) * n := by
      let eY : Y ≃ₗ[ℂ] (codS → ℂ) :=
        { toFun := fun y x => y.1 (x.1.1, x.2)
          invFun := fun g => ⟨fun ⟨J, c⟩ => if h : i₀ ∉ J.1 then g (⟨J, h⟩, c) else 0,
            fun J c h => by simp [h]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun y => Subtype.ext (funext fun ⟨J, c⟩ => by
            by_cases h : i₀ ∉ J.1
            · simp [h]
            · push_neg at h; simp [h, y.2 J c h])
          right_inv := fun g => funext fun ⟨⟨J, h⟩, c⟩ => by simp [h] }
      rw [LinearEquiv.finrank_eq eY, Module.finrank_pi, Fintype.card_prod, hcard_not0 (p + 1), Fintype.card_fin]
    have hlt_ch : Nat.choose (2 * p) (p + 1) < Nat.choose (2 * p) p := by
      have hid := Nat.choose_succ_right_eq (2 * p) p
      have : 2 * p - p = p := by omega
      rw [this] at hid
      have hpos : 0 < Nat.choose (2 * p) p := Nat.choose_pos (by omega)
      have hmul : Nat.choose (2 * p) (p + 1) * (p + 1) < Nat.choose (2 * p) p * (p + 1) := by
        rw [hid]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self p) hpos
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hpos_ker : 0 < Module.finrank ℂ (LinearMap.ker fRes) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker fRes
      have hrle : Module.finrank ℂ (LinearMap.range fRes) ≤ Module.finrank ℂ Y := Submodule.finrank_le _
      rw [hU_dim] at hrn; rw [hY_dim] at hrle
      have hlt_prod := Nat.mul_lt_mul_of_pos_right hlt_ch hn
      omega
    have hker_le : Module.finrank ℂ (LinearMap.ker fRes) ≤
        Module.finrank ℂ (LinearMap.ker (koszulFlat p (mapA M T)).mulVecLin) := by
      let incl : LinearMap.ker fRes →ₗ[ℂ] LinearMap.ker (koszulFlat p (mapA M T)).mulVecLin :=
        { toFun := fun w => ⟨w.1.1, congrArg Subtype.val w.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact LinearMap.finrank_le_finrank_of_injective (f := incl)
        fun w₁ w₂ h => by
          have hw : w₁.1.1 = w₂.1.1 :=
            congrArg (fun z : LinearMap.ker (koszulFlat p (mapA M T)).mulVecLin => z.1) h
          exact Subtype.ext (Subtype.ext hw)
    omega
  · -- `B`-conciseness.
    intro ψ hψ
    let S0 : SubFin q p := ⟨(Finset.range p).attach.image fun t => ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩,
      by rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
           Finset.card_attach, Finset.card_range]⟩
    let w : SubFin q p × Fin n → ℂ := fun ⟨I, b⟩ => if I = S0 then ψ b else 0
    have hw0 : (koszulFlat p T).mulVec w = 0 := by
      funext ⟨J, c⟩
      rw [Pi.zero_apply, koszulFlat_mulVec_apply']
      refine Finset.sum_eq_zero fun ⟨a, ha⟩ _ => ?_
      by_cases hI : (⟨J.1.erase a, by rw [Finset.card_erase_of_mem ha, J.2]; omega⟩ : SubFin q p) = S0
      · refine mul_eq_zero_of_right _ ?_
        have hsum : ∑ b : Fin n, T a b c * w (⟨J.1.erase a, by rw [Finset.card_erase_of_mem ha, J.2]; omega⟩, b) = ∑ b : Fin n, ψ b * T a b c :=
          Finset.sum_congr rfl fun b _ => by simp [w, hI, mul_comm]
        rw [hsum, hψ a c]
      · simp [w, hI]
    funext b; simpa [w] using congrFun (hinj w hw0) (S0, b)
  · -- `C`-conciseness.
    intro χ hχ
    let J0 : SubFin q (p + 1) := ⟨(Finset.range (p + 1)).attach.image fun t => ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩,
      by rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
           Finset.card_attach, Finset.card_range]⟩
    let y : SubFin q (p + 1) × Fin n → ℂ := fun ⟨J, c⟩ => if J = J0 then χ c else 0
    have hy0 : (koszulFlat p T)ᵀ.mulVec y = 0 := by
      funext ⟨I, b⟩
      rw [Pi.zero_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, koszulFlat]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single J0 (fun J _ hne => Finset.sum_eq_zero fun c _ => by simp [y, hne])
        (fun h => absurd (mem_univ J0) h)]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs
      · have : ∑ c : Fin n, (-1 : ℂ) ^ (I.1.filter fun x => x < a).card * T a b c * y (J0, c) =
          (-1 : ℂ) ^ (I.1.filter fun x => x < a).card * ∑ c : Fin n, χ c * T a b c := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by simp [y]; ring
        rw [this, hχ a b, mul_zero]
      · simp
    funext c; simpa [y] using congrFun (htr_inj y hy0) (J0, c)

/-- Semigroup closure at `q = 9`: `{5, 6, 9, 13}` covers every `n ≥ 9`. -/
lemma semigroup_q9_ge_9 (n : ℕ) (hn : 9 ≤ n) :
    ∃ α β γ δ : ℕ, n = α * 5 + β * 6 + γ * 9 + δ * 13 := by
  by_cases h13 : n = 13
  · exact ⟨0, 0, 0, 1, by omega⟩
  · have hmem : ∃ α β γ : ℕ, n = α * 5 + β * 6 + γ * 9 := by
      rw [semigroup3_iff_intervals 4 n]
      by_cases h12 : n ≤ 12
      · exact ⟨2, by omega, by omega⟩
      · have h := (corollary_3_5_part2 (p := 4) (by omega)).1 n (by omega)
        exact (semigroup3_iff_intervals 4 n).mp h
    rcases hmem with ⟨α, β, γ, rfl⟩
    exact ⟨α, β, γ, 0, by omega⟩

/-- Semigroup closure at `q = 11`: `{6, 7, 11, 15, 16}` covers every `n ≥ 11`. -/
lemma semigroup_q11_ge_11 (n : ℕ) (hn : 11 ≤ n) :
    ∃ α β γ δ ε : ℕ, n = α * 6 + β * 7 + γ * 11 + δ * 15 + ε * 16 := by
  by_cases h15 : n = 15
  · exact ⟨0, 0, 0, 1, 0, by omega⟩
  by_cases h16 : n = 16
  · exact ⟨0, 0, 0, 0, 1, by omega⟩
  · have hmem : ∃ α β γ : ℕ, n = α * 6 + β * 7 + γ * 11 := by
      rw [semigroup3_iff_intervals 5 n]
      by_cases h14 : n ≤ 14
      · exact ⟨2, by omega, by omega⟩
      · have h := (corollary_3_5_part2 (p := 5) (by omega)).1 n (by omega)
        exact (semigroup3_iff_intervals 5 n).mp h
    rcases hmem with ⟨α, β, γ, rfl⟩
    exact ⟨α, β, γ, 0, 0, by omega⟩

/-- **Proposition 3.6 (Structural wrapper for exact closure of `q = 9` and `q = 11` for all `n ≥ q`).**
Takes only the three finite integer matrix-rank certificates verified in `verification/`. -/
theorem proposition_3_6_from_certs
    (h9_13 : 13 * Nat.choose 9 4 ≤ (koszulFlat 4
      (jetTensor 9 3 13 (fun a => (a.1 : ℂ)) ![5, 4, 3, 1] (by simp [Fin.sum_univ_four]))).rank)
    (h11_15 : 15 * Nat.choose 11 5 ≤ (koszulFlat 5
      (jetTensor 11 3 15 (fun a => (a.1 : ℂ)) ![6, 5, 3, 1] (by simp [Fin.sum_univ_four]))).rank)
    (h11_16 : 16 * Nat.choose 11 5 ≤ (koszulFlat 5
      (jetTensor 11 3 16 (fun a => (a.1 : ℂ)) ![6, 5, 3, 2] (by simp [Fin.sum_univ_four]))).rank) :
    (∀ n : ℕ, 9 ≤ n → optimalPotency 9 n n = 9 / 5 * n) ∧
    (∀ n : ℕ, 11 ≤ n → optimalPotency 11 n n = 11 / 6 * n) := by
  refine ⟨?_, ?_⟩
  · have h := corollary_3_5_part3 (p := 4) (by omega) fun d hlo hhi => by
      have hd : d = 13 := by omega
      subst hd; exact ⟨_, h9_13⟩
    intro n hn; have := h n hn; norm_num at this; exact this
  · have h := corollary_3_5_part3 (p := 5) (by omega) fun d hlo hhi => by
      have hd : d = 15 ∨ d = 16 := by omega
      rcases hd with rfl | rfl
      · exact ⟨_, h11_15⟩
      · exact ⟨_, h11_16⟩
    intro n hn; have := h n hn; norm_num at this; exact this

end

end FlatteningBarriers
