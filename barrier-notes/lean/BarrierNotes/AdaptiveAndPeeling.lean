import BarrierNotes.ShiftedMatrix

/-!
# Theorems 3.1, 3.3 and Corollary 3.2: Adaptive Hyperplane Collapse and `Q_1`-Peeling Ceilings

This module formalizes:
- Theorem 3.1 (`theorem_3_1_adaptive_frac` and `theorem_3_1_eps_small`): universal collapse
  of `ε`-adaptive signed hyperplane witnesses on `M(f) - ε J` (Eq. (3.1));
- Corollary 3.2 (`corollary_3_2_amc_frac`): tautological DNF splitting in unpeeled
  `ΣΠΣ-AMC`, proving `rk_+^{⊗,frac}(χ(A) - ε χ(1)) ≤ |A| + ε 2^m`;
- Theorem 3.3 (`theorem_3_3_peeling_ceiling` and `theorem_3_3_scale_invariant`):
  universal `Q_1`-peeling ceiling (Eq. (3.2)) without scale invariance, plus the
  `ε_0 ∈ (ε, 1]` split `2n + (ε / ε_0) rk_+(M(f) - ε_0 J)` under scale invariance.
-/

open scoped BigOperators
open Finset

namespace BarrierNotes

/-! ## Theorem 3.1: Adaptive Signed Hyperplane Collapse (Eq. (3.1)) -/

/-- Convex-splitting upper bound `rk_+^{frac}(M^ε) ≤ rk_+^{frac}(M(f)) + ε rk_+^{frac}(M(f) - J)`. -/
theorem rkpFrac_shiftedMat_le {n : ℕ} (f : BoolFunc n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    rkpFrac (shiftedMat f ε) ≤ rkpFrac (sepMat f) + ε * rkpFrac (shiftedMat f 1) := by
  have hsep_nn : IsNonneg (sepMat f) := fun x y => by
    simp [sepMat]
  have hsh1_nn : IsNonneg (shiftedMat f 1) := shiftedMat_nonneg_of_le_one f le_rfl
  have hpair : ∀ s₁ s₂ : ℝ, FracDecompSum (sepMat f) s₁ → FracDecompSum (shiftedMat f 1) s₂ →
      rkpFrac (shiftedMat f ε) ≤ s₁ + ε * s₂ := by
    rintro s₁ s₂ ⟨m₁, lam₁, S, hlam₁, hSbox, hSsum, rfl⟩ ⟨m₂, lam₂, T, hlam₂, hTbox, hTsum, rfl⟩
    apply rkpFrac_le_of_decomp
    let lam : Fin (m₁ + m₂) → ℝ := Fin.addCases lam₁ (fun k => ε * lam₂ k)
    let R : Fin (m₁ + m₂) → Matrix (PosSet f) (NegSet f) ℝ :=
      Fin.addCases (fun j => (1 - ε) • S j) T
    refine ⟨m₁ + m₂, lam, R, ?_, ?_, ?_, ?_⟩
    · intro idx
      refine Fin.addCases ?_ ?_ idx
      · intro j; simpa [lam] using hlam₁ j
      · intro k; simpa [lam] using mul_nonneg hε0 (hlam₂ k)
    · intro idx
      refine Fin.addCases ?_ ?_ idx
      · intro j
        simp only [R, Fin.addCases_left]
        refine ⟨(hSbox j).1.smul (by linarith), fun x y => ?_⟩
        have hSj := (hSbox j).2 x y
        have hd : (1 : ℝ) ≤ (hammingDist x.1 y.1 : ℝ) := by
          exact_mod_cast hammingDist_pos_of_pos_neg x y
        simp only [Matrix.smul_apply, smul_eq_mul, sepMat, shiftedMat] at hSj ⊢
        nlinarith
      · intro k
        simp only [R, Fin.addCases_right]
        refine ⟨(hTbox k).1, fun x y => ?_⟩
        have hTk := (hTbox k).2 x y
        simp only [shiftedMat] at hTk ⊢
        linarith
    · rw [Fin.sum_univ_add]
      have hleft : (∑ j : Fin m₁, lam (Fin.castAdd m₂ j) • R (Fin.castAdd m₂ j)) =
          (1 - ε) • sepMat f := by
        simp only [lam, R, Fin.addCases_left]
        rw [hSsum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, smul_smul, mul_comm]
      have hright : (∑ k : Fin m₂, lam (Fin.natAdd m₁ k) • R (Fin.natAdd m₁ k)) =
          ε • shiftedMat f 1 := by
        simp only [lam, R, Fin.addCases_right]
        rw [hTsum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul]
      rw [hleft, hright]
      ext x y
      simp only [shiftedMat, sepMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · rw [Fin.sum_univ_add]
      simp only [lam, Fin.addCases_left, Fin.addCases_right, Finset.mul_sum]
  have h1 : ∀ s₂ : ℝ, FracDecompSum (shiftedMat f 1) s₂ →
      rkpFrac (shiftedMat f ε) - ε * s₂ ≤ rkpFrac (sepMat f) := by
    intro s₂ hs₂
    apply le_csInf (nonempty_fracDecompSum hsep_nn)
    intro s₁ hs₁
    linarith [hpair s₁ s₂ hs₁ hs₂]
  by_cases hεz : ε = 0
  · subst hεz
    obtain ⟨s₂, hs₂⟩ := nonempty_fracDecompSum hsh1_nn
    have := h1 s₂ hs₂
    linarith
  · have hε_pos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hεz)
    have h2 : (rkpFrac (shiftedMat f ε) - rkpFrac (sepMat f)) / ε ≤ rkpFrac (shiftedMat f 1) := by
      apply le_csInf (nonempty_fracDecompSum hsh1_nn)
      intro s₂ hs₂
      rw [div_le_iff₀ hε_pos]
      linarith [h1 s₂ hs₂]
    have := (div_le_iff₀ hε_pos).mp h2
    linarith

/-- Theorem 3.1 (Eq. (3.1)): universal collapse of `ε`-adaptive signed hyperplane witnesses. -/
theorem theorem_3_1_adaptive_frac {n : ℕ} (hn : 1 ≤ n) (f : BoolFunc n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (W : Matrix (PosSet f) (NegSet f) ℝ) (hα : 0 < alphaBox W (shiftedMat f ε)) :
    rrRatio W (shiftedMat f ε) ≤ rkpFrac (shiftedMat f ε) ∧
    rkpFrac (shiftedMat f ε) ≤ rkpFrac (sepMat f) + ε * rkpFrac (shiftedMat f 1) ∧
    rkpFrac (sepMat f) + ε * rkpFrac (shiftedMat f 1) ≤
      2 * (n : ℝ) + ε * (min (Fintype.card (PosSet f)) (Fintype.card (NegSet f)) : ℝ) ∧
    2 * (n : ℝ) + ε * (min (Fintype.card (PosSet f)) (Fintype.card (NegSet f)) : ℝ) ≤
      2 * (n : ℝ) + ε * (2 : ℝ) ^ (n - 1) := by
  have hsep_nn : IsNonneg (sepMat f) := fun _ _ => by simp [sepMat]
  have hsh1_nn : IsNonneg (shiftedMat f 1) := shiftedMat_nonneg_of_le_one f le_rfl
  have hshε_nn : IsNonneg (shiftedMat f ε) := shiftedMat_nonneg_of_le_one f hε1.le
  have h1 : rrRatio W (shiftedMat f ε) ≤ rkpFrac (shiftedMat f ε) :=
    rr_le_rkpFrac hshε_nn W hα
  have h2 : rkpFrac (shiftedMat f ε) ≤ rkpFrac (sepMat f) + ε * rkpFrac (shiftedMat f 1) :=
    rkpFrac_shiftedMat_le f hε0.le hε1.le
  have hsep_le : rkpFrac (sepMat f) ≤ 2 * (n : ℝ) := by
    calc rkpFrac (sepMat f) ≤ (rkp (sepMat f) : ℝ) := rkpFrac_le_rkp hsep_nn
      _ ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast sepMat_rkp_le f
      _ = 2 * (n : ℝ) := by push_cast; ring
  have hsh1_le : rkpFrac (shiftedMat f 1) ≤
      (min (Fintype.card (PosSet f)) (Fintype.card (NegSet f)) : ℝ) := by
    calc rkpFrac (shiftedMat f 1) ≤ (rkp (shiftedMat f 1) : ℝ) := rkpFrac_le_rkp hsh1_nn
      _ ≤ (min (Fintype.card (PosSet f)) (Fintype.card (NegSet f)) : ℝ) := by
        exact_mod_cast shifted1_rkp_le_min f
  have h3 : rkpFrac (sepMat f) + ε * rkpFrac (shiftedMat f 1) ≤
      2 * (n : ℝ) + ε * (min (Fintype.card (PosSet f)) (Fintype.card (NegSet f)) : ℝ) := by
    nlinarith
  have hmin_le : (min (Fintype.card (PosSet f)) (Fintype.card (NegSet f)) : ℝ) ≤
      (2 : ℝ) ^ (n - 1) := by
    exact_mod_cast min_card_pos_neg_le hn f
  have h4 : 2 * (n : ℝ) + ε * (min (Fintype.card (PosSet f)) (Fintype.card (NegSet f)) : ℝ) ≤
      2 * (n : ℝ) + ε * (2 : ℝ) ^ (n - 1) := by
    nlinarith
  exact ⟨h1, h2, h3, h4⟩

/-- Theorem 3.1 specialization for `ε ∈ (0, 2^{-n}]`: `RR(W^ε; M^ε) ≤ 2n + 1/2`. -/
theorem theorem_3_1_eps_small {n : ℕ} (hn : 1 ≤ n) (f : BoolFunc n)
    {ε : ℝ} (hε0 : 0 < ε) (hε_small : ε ≤ 1 / (2 : ℝ) ^ n)
    (W : Matrix (PosSet f) (NegSet f) ℝ) (hα : 0 < alphaBox W (shiftedMat f ε)) :
    rrRatio W (shiftedMat f ε) ≤ 2 * (n : ℝ) + 1 / 2 := by
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hε1 : ε < 1 := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    have hhalf : 1 / (2 : ℝ) ^ n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hthm := theorem_3_1_adaptive_frac hn f hε0 hε1 W hα
  have hprod : ε * (2 : ℝ) ^ (n - 1) ≤ 1 / 2 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    calc ε * (2 : ℝ) ^ (n - 1) ≤ (1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ (n - 1) :=
          mul_le_mul_of_nonneg_right hε_small hpos.le
      _ = 1 / 2 := by rw [hpow]; field_simp [hpos.ne']
  linarith [hthm.1, hthm.2.1, hthm.2.2.1, hthm.2.2.2]

/-! ## Corollary 3.2: Unpeeled `ΣΠΣ-AMC` Fractional Collapse -/

/-- Set-multilinear tensor on `m` Boolean variables (coefficient function on `{0, 1}^m`). -/
abbrev SetMultTensor (m : ℕ) := BoolVec m → ℝ

def TensorNonneg {m : ℕ} (X : SetMultTensor m) : Prop :=
  ∀ σ, 0 ≤ X σ

def TensorLe {m : ℕ} (R X : SetMultTensor m) : Prop :=
  ∀ σ, R σ ≤ X σ

/-- Nonnegative rank-one set-multilinear product tensor `∏_{i=1}^m (u_{i,0} x_i^0 + u_{i,1} x_i^1)`. -/
def IsNonnegProdTensor {m : ℕ} (R : SetMultTensor m) : Prop :=
  ∃ u : Fin m → Bool → ℝ, (∀ i b, 0 ≤ u i b) ∧ ∀ σ, R σ = ∏ i : Fin m, u i (σ i)

lemma IsNonnegProdTensor.nonneg {m : ℕ} {R : SetMultTensor m} (h : IsNonnegProdTensor R) :
    TensorNonneg R := by
  rcases h with ⟨u, hu, hR⟩
  intro σ
  rw [hR]
  exact Finset.prod_nonneg fun i _ => hu i (σ i)

/-- Nonnegative scaled rank-one set-multilinear product tensor `c · ∏_i u_i(σ_i)` (`c ≥ 0`),
which coincides identically with `∏_i u'_i(σ_i)` for every `m ≥ 1` and handles `m = 0` uniformly. -/
def IsNonnegRankOneTensor {m : ℕ} (R : SetMultTensor m) : Prop :=
  ∃ (c : ℝ) (u : Fin m → Bool → ℝ), 0 ≤ c ∧ (∀ i b, 0 ≤ u i b) ∧
    ∀ σ, R σ = c * ∏ i : Fin m, u i (σ i)

lemma IsNonnegRankOneTensor.nonneg {m : ℕ} {R : SetMultTensor m}
    (h : IsNonnegRankOneTensor R) : TensorNonneg R := by
  rcases h with ⟨c, u, hc, hu, hR⟩
  intro σ
  rw [hR]
  exact mul_nonneg hc (Finset.prod_nonneg fun i _ => hu i (σ i))

lemma IsNonnegRankOneTensor.smul {m : ℕ} {R : SetMultTensor m} {a : ℝ}
    (ha : 0 ≤ a) (h : IsNonnegRankOneTensor R) : IsNonnegRankOneTensor (a • R) := by
  rcases h with ⟨c, u, hc, hu, hR⟩
  refine ⟨a * c, u, mul_nonneg ha hc, hu, fun σ => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hR, mul_assoc]

lemma isNonnegRankOneTensor_iff_prod {m : ℕ} (hm : 1 ≤ m) (R : SetMultTensor m) :
    IsNonnegRankOneTensor R ↔ IsNonnegProdTensor R := by
  constructor
  · rintro ⟨c, u, hc, hu, hR⟩
    let i₀ : Fin m := ⟨0, hm⟩
    refine ⟨fun i b => if i = i₀ then c * u i b else u i b,
      fun i b => by dsimp only; split_ifs; exact mul_nonneg hc (hu i b); exact hu i b,
      fun σ => ?_⟩
    rw [hR]
    have hmul : (∏ i : Fin m, if i = i₀ then c * u i (σ i) else u i (σ i)) =
        (∏ i : Fin m, if i = i₀ then c else 1) * (∏ i : Fin m, u i (σ i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by split_ifs <;> ring
    rw [hmul, Finset.prod_ite_eq']
    simp
  · rintro ⟨u, hu, hR⟩
    exact ⟨1, u, zero_le_one, hu, fun σ => by rw [one_mul, hR]⟩

def HasTensorNonnegRankLe {m : ℕ} (X : SetMultTensor m) (r : ℕ) : Prop :=
  ∃ R : Fin r → SetMultTensor m, (∀ j, IsNonnegRankOneTensor (R j)) ∧ X = ∑ j, R j

/-- Set-multilinear tensor nonnegative rank `rk_+^⊗(X)`. -/
noncomputable def rkpt {m : ℕ} (X : SetMultTensor m) : ℕ :=
  sInf {r : ℕ | HasTensorNonnegRankLe X r}

lemma rkpt_le_of_decomp {m : ℕ} {X : SetMultTensor m} {r : ℕ}
    (h : HasTensorNonnegRankLe X r) : rkpt X ≤ r :=
  Nat.sInf_le h

lemma rkpt_zero {m : ℕ} : rkpt (0 : SetMultTensor m) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply rkpt_le_of_decomp
  exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp⟩

/-- Monomial indicator tensor at assignment `σ₀ ∈ {0, 1}^m`. -/
def monomialTensor {m : ℕ} (σ₀ : BoolVec m) : SetMultTensor m :=
  fun σ => ∏ i : Fin m, if σ i = σ₀ i then 1 else 0

lemma monomialTensor_eq_ite {m : ℕ} (σ₀ σ : BoolVec m) :
    monomialTensor σ₀ σ = if σ = σ₀ then 1 else 0 := by
  unfold monomialTensor
  by_cases h : σ = σ₀
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ i : Fin m, σ i ≠ σ₀ i := by
      by_contra hall; push_neg at hall; exact h (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (mem_univ i₀) (by simp [hi₀])

lemma monomialTensor_isRankOne {m : ℕ} (σ₀ : BoolVec m) :
    IsNonnegRankOneTensor (monomialTensor σ₀) :=
  ⟨1, fun i b => if b = σ₀ i then 1 else 0, zero_le_one,
    fun _ _ => by dsimp only; split_ifs <;> norm_num, fun σ => by simp [monomialTensor]⟩

lemma hasTensorNonnegRankLe_two_pow {m : ℕ} {X : SetMultTensor m} (hX : TensorNonneg X) :
    HasTensorNonnegRankLe X (2 ^ m) := by
  let e : Fin (2 ^ m) ≃ BoolVec m :=
    (Fintype.equivOfCardEq (by simp [Fintype.card_bool, Fintype.card_fin])).symm
  refine ⟨fun j => X (e j) • monomialTensor (e j),
    fun j => (monomialTensor_isRankOne (e j)).smul (hX (e j)), ?_⟩
  funext σ
  rw [Finset.sum_apply, Fintype.sum_equiv e _ (fun τ => (X τ • monomialTensor τ) σ) (fun _ => rfl)]
  rw [Finset.sum_eq_single σ]
  · simp [monomialTensor_eq_ite]
  · intro τ _ hτ
    simp [monomialTensor_eq_ite, Ne.symm hτ]
  · intro h; exact absurd (mem_univ _) h

lemma hasTensorNonnegRankLe_rkpt {m : ℕ} {X : SetMultTensor m} (hX : TensorNonneg X) :
    HasTensorNonnegRankLe X (rkpt X) :=
  Nat.sInf_mem (s := {r : ℕ | HasTensorNonnegRankLe X r}) ⟨2 ^ m, hasTensorNonnegRankLe_two_pow hX⟩

lemma rkpt_le_two_pow {m : ℕ} {X : SetMultTensor m} (hX : TensorNonneg X) :
    rkpt X ≤ 2 ^ m :=
  rkpt_le_of_decomp (hasTensorNonnegRankLe_two_pow hX)

def TensorRankOneBox {m : ℕ} (X : SetMultTensor m) : Set (SetMultTensor m) :=
  {R | IsNonnegRankOneTensor R ∧ TensorLe R X}

def TensorFracDecompSum {m : ℕ} (X : SetMultTensor m) (s : ℝ) : Prop :=
  ∃ (k : ℕ) (lam : Fin k → ℝ) (R : Fin k → SetMultTensor m),
    (∀ j, 0 ≤ lam j) ∧ (∀ j, R j ∈ TensorRankOneBox X) ∧
    X = ∑ j, lam j • R j ∧ s = ∑ j, lam j

/-- Set-multilinear fractional nonnegative rank `rk_+^{⊗,frac}(X)`. -/
noncomputable def rkptFrac {m : ℕ} (X : SetMultTensor m) : ℝ :=
  sInf {s : ℝ | TensorFracDecompSum X s}

lemma bddBelow_tensorFracDecompSum {m : ℕ} (X : SetMultTensor m) :
    BddBelow {s : ℝ | TensorFracDecompSum X s} := by
  refine ⟨0, ?_⟩
  rintro s ⟨k, lam, _, hlam, _, _, rfl⟩
  exact Finset.sum_nonneg fun j _ => hlam j

lemma rkptFrac_zero {m : ℕ} : rkptFrac (0 : SetMultTensor m) = 0 := by
  apply le_antisymm
  · exact csInf_le (bddBelow_tensorFracDecompSum _)
      ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, by simp, by simp⟩
  · have hne : {s : ℝ | TensorFracDecompSum (0 : SetMultTensor m) s}.Nonempty :=
      ⟨0, 0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, by simp, by simp⟩
    apply le_csInf hne
    rintro s ⟨k, lam, _, hlam, _, _, rfl⟩
    exact Finset.sum_nonneg fun j _ => hlam j

/-- Characteristic tensor of a single DNF conjunction `c : Fin m → Option Bool`. -/
def termTensor {m : ℕ} (c : Fin m → Option Bool) : SetMultTensor m :=
  fun σ => ∏ i : Fin m, match c i with | none => 1 | some b => if σ i = b then 1 else 0

lemma termTensor_isRankOne {m : ℕ} (c : Fin m → Option Bool) :
    IsNonnegRankOneTensor (termTensor c) :=
  ⟨1, fun i b => match c i with | none => 1 | some b₀ => if b = b₀ then 1 else 0,
    zero_le_one,
    fun i b => by
      dsimp only
      cases c i with
      | none => norm_num
      | some b₀ => dsimp only; split_ifs <;> norm_num,
    fun σ => by simp [termTensor]⟩

/-- Characteristic tensor `χ(A)` of a `T`-term DNF `A` on `m` Boolean variables. -/
def chiDNF {m T : ℕ} (A : Fin T → Fin m → Option Bool) : SetMultTensor m :=
  ∑ t : Fin T, termTensor (A t)

/-- Characteristic tensor `χ(1) = ∏_{i=1}^m (x_i^0 + x_i^1)` (constant `1` on `{0, 1}^m`). -/
def chiOne (m : ℕ) : SetMultTensor m :=
  fun _ => 1

/-- `A` is a tautological DNF iff every assignment satisfies at least one term (`χ(A) ≥ χ(1)`). -/
def IsTautologyDNF {m T : ℕ} (A : Fin T → Fin m → Option Bool) : Prop :=
  ∀ σ : BoolVec m, 1 ≤ chiDNF A σ

/-- Corollary 3.2: unpeeled `ΣΠΣ-AMC` fractional nonnegative rank collapse. -/
theorem corollary_3_2_amc_frac {m T : ℕ} (A : Fin T → Fin m → Option Bool)
    (htaut : IsTautologyDNF A) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    rkptFrac (fun σ => chiDNF A σ - ε * chiOne m σ) ≤
      (rkpt (chiDNF A) : ℝ) + ε * (rkpt (fun σ => chiDNF A σ - chiOne m σ) : ℝ) ∧
    (rkpt (chiDNF A) : ℝ) + ε * (rkpt (fun σ => chiDNF A σ - chiOne m σ) : ℝ) ≤
      (T : ℝ) + ε * (2 : ℝ) ^ m := by
  have hA_nn : TensorNonneg (chiDNF A) := fun σ => le_trans zero_le_one (htaut σ)
  have hsub_nn : TensorNonneg (fun σ => chiDNF A σ - chiOne m σ) := fun σ => by
    simp only [chiOne]; linarith [htaut σ]
  let rA := rkpt (chiDNF A)
  let rSub := rkpt (fun σ => chiDNF A σ - chiOne m σ)
  obtain ⟨S, hS_rk1, hS_sum⟩ := hasTensorNonnegRankLe_rkpt hA_nn
  obtain ⟨U, hU_rk1, hU_sum⟩ := hasTensorNonnegRankLe_rkpt hsub_nn
  have hfrac : rkptFrac (fun σ => chiDNF A σ - ε * chiOne m σ) ≤ (rA : ℝ) + ε * (rSub : ℝ) := by
    apply csInf_le (bddBelow_tensorFracDecompSum _)
    let lam : Fin (rA + rSub) → ℝ := Fin.addCases (fun _ => 1) (fun _ => ε)
    let R : Fin (rA + rSub) → SetMultTensor m :=
      Fin.addCases (fun j => (1 - ε) • S j) U
    refine ⟨rA + rSub, lam, R, ?_, ?_, ?_, ?_⟩
    · intro idx
      refine Fin.addCases (fun _ => by simp [lam]) (fun _ => by simp [lam, hε0.le]) idx
    · intro idx
      refine Fin.addCases ?_ ?_ idx
      · intro j
        simp only [R, Fin.addCases_left]
        refine ⟨(hS_rk1 j).smul (by linarith), fun σ => ?_⟩
        have hSj : S j σ ≤ chiDNF A σ := by
          rw [hS_sum, Finset.sum_apply]
          exact Finset.single_le_sum (f := fun j' => S j' σ)
            (fun j' _ => (hS_rk1 j').nonneg σ) (mem_univ j)
        have h1 : 1 ≤ chiDNF A σ := htaut σ
        simp only [Pi.smul_apply, smul_eq_mul, chiOne]
        nlinarith
      · intro k
        simp only [R, Fin.addCases_right]
        refine ⟨hU_rk1 k, fun σ => ?_⟩
        have hUk : U k σ ≤ chiDNF A σ - chiOne m σ := by
          have := congrFun hU_sum σ
          rw [Finset.sum_apply] at this
          rw [this]
          exact Finset.single_le_sum (f := fun k' => U k' σ)
            (fun k' _ => (hU_rk1 k').nonneg σ) (mem_univ k)
        simp only [chiOne] at hUk ⊢
        linarith
    · funext σ
      rw [Finset.sum_apply, Fin.sum_univ_add]
      have hL : (∑ j : Fin rA, (lam (Fin.castAdd rSub j) • R (Fin.castAdd rSub j)) σ) =
          (1 - ε) * chiDNF A σ := by
        simp only [lam, R, Fin.addCases_left, Pi.smul_apply, smul_eq_mul, one_mul,
          ← Finset.mul_sum]
        rw [← Finset.sum_apply, ← hS_sum]
      have hR : (∑ k : Fin rSub, (lam (Fin.natAdd rA k) • R (Fin.natAdd rA k)) σ) =
          ε * (chiDNF A σ - chiOne m σ) := by
        simp only [lam, R, Fin.addCases_right, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [← Finset.sum_apply, ← hU_sum]
      rw [hL, hR]
      ring
    · rw [Fin.sum_univ_add]
      simp [lam, mul_comm]
  have hrA_le : rA ≤ T :=
    rkpt_le_of_decomp ⟨fun t => termTensor (A t), fun t => termTensor_isRankOne (A t), rfl⟩
  have hrSub_le : rSub ≤ 2 ^ m := rkpt_le_two_pow hsub_nn
  have hbound : (rA : ℝ) + ε * (rSub : ℝ) ≤ (T : ℝ) + ε * (2 : ℝ) ^ m := by
    have h1 : (rA : ℝ) ≤ (T : ℝ) := by exact_mod_cast hrA_le
    have h2 : (rSub : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hrSub_le
    nlinarith
  exact ⟨hfrac, hbound⟩

/-! ## Theorem 3.3: Universal `Q_1`-Peeling Ceiling (Eq. (3.2) and Scale-Invariant Split) -/

open Classical in
/-- Canonical non-scale-invariant `Q_1`-peeling decomposition (Theorem 3.3, Eq. (3.2)).
No scale invariance on `L` is assumed; only `L ⊆ RankOneBox (M^ε)` and `Q_1`-free inclusion.
Given any optimal nonnegative rank-one decomposition `M(f) - J = ∑_{k=1}^{r₁} T_k`
(which exists by `hasNonnegRankLe_rkp`), `P_can` and `H_can` are defined explicitly as the
`L`-partition of `{(1 - ε) • L_{i,a}} ∪ {ε • T_k}`. -/
theorem theorem_3_3_peeling_ceiling {n : ℕ} (hn : 1 ≤ n) (f : BoolFunc n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (L : Set (Matrix (PosSet f) (NegSet f) ℝ))
    (hL_sub : L ⊆ RankOneBox (shiftedMat f ε))
    (hL_Q1 : ∀ R ∈ RankOneBox (shiftedMat f ε), mu_k f 1 R = 0 → R ∈ L)
    (T : Fin (rkp (shiftedMat f 1)) → Matrix (PosSet f) (NegSet f) ℝ)
    (hT_rk1 : ∀ k, IsNonnegRankOne (T k))
    (hT_sum : shiftedMat f 1 = ∑ k, T k) :
    let P_can : Matrix (PosSet f) (NegSet f) ℝ :=
      (∑ p : Fin n × Bool, if (1 - ε) • L_ia f p.1 p.2 ∈ L then 0 else (1 - ε) • L_ia f p.1 p.2) +
      (∑ k : Fin (rkp (shiftedMat f 1)), if ε • T k ∈ L then 0 else ε • T k)
    let H_can : Matrix (PosSet f) (NegSet f) ℝ :=
      (∑ p : Fin n × Bool, if (1 - ε) • L_ia f p.1 p.2 ∈ L then (1 - ε) • L_ia f p.1 p.2 else 0) +
      (∑ k : Fin (rkp (shiftedMat f 1)), if ε • T k ∈ L then ε • T k else 0)
    (∀ p : Fin n × Bool, (1 - ε) • L_ia f p.1 p.2 ∈ RankOneBox (shiftedMat f ε)) ∧
    (∀ k : Fin (rkp (shiftedMat f 1)), ε • T k ∈ RankOneBox (shiftedMat f ε)) ∧
    shiftedMat f ε = P_can + H_can ∧
    ∀ W : Matrix (PosSet f) (NegSet f) ℝ, 0 < alphaL L W →
      matInner W H_can / alphaL L W ≤
        ((univ.filter fun p : Fin n × Bool =>
          (1 - ε) • L_ia f p.1 p.2 ∈ L).card : ℝ) + ε * (rkp (shiftedMat f 1) : ℝ) ∧
      ((univ.filter fun p : Fin n × Bool =>
          (1 - ε) • L_ia f p.1 p.2 ∈ L).card : ℝ) + ε * (rkp (shiftedMat f 1) : ℝ) ≤
        2 * (n : ℝ) + ε * (min (Fintype.card (PosSet f)) (Fintype.card (NegSet f)) : ℝ) ∧
      2 * (n : ℝ) + ε * (min (Fintype.card (PosSet f)) (Fintype.card (NegSet f)) : ℝ) ≤
        2 * (n : ℝ) + ε * (2 : ℝ) ^ (n - 1) := by
  intro P_can H_can
  let r₁ := rkp (shiftedMat f 1)
  have hL_box : ∀ p : Fin n × Bool, (1 - ε) • L_ia f p.1 p.2 ∈ RankOneBox (shiftedMat f ε) := by
    intro p
    refine ⟨(L_ia_isNonnegRankOne f p.1 p.2).smul (by linarith : 0 ≤ 1 - ε), fun x y => ?_⟩
    have hL_le_sep : L_ia f p.1 p.2 x y ≤ sepMat f x y := by
      rw [sepMat_eq_sum_Lia]
      simp only [Matrix.sum_apply]
      have hinner : L_ia f p.1 p.2 x y ≤ ∑ a : Bool, L_ia f p.1 a x y :=
        Finset.single_le_sum (f := fun a => L_ia f p.1 a x y)
          (fun a _ => (L_ia_isNonnegRankOne f p.1 a).isNonneg x y) (mem_univ p.2)
      have houter : (∑ a : Bool, L_ia f p.1 a x y) ≤ ∑ i : Fin n, ∑ a : Bool, L_ia f i a x y :=
        Finset.single_le_sum (f := fun i => ∑ a : Bool, L_ia f i a x y)
          (fun i _ => Finset.sum_nonneg fun a _ => (L_ia_isNonnegRankOne f i a).isNonneg x y)
          (mem_univ p.1)
      exact hinner.trans houter
    have hsep_ge1 : (1 : ℝ) ≤ sepMat f x y := by
      simp only [sepMat]
      exact_mod_cast hammingDist_pos_of_pos_neg x y
    simp only [Matrix.smul_apply, smul_eq_mul, shiftedMat, sepMat] at hL_le_sep hsep_ge1 ⊢
    nlinarith
  have hTk_mem : ∀ k : Fin r₁,
      T k ∈ L ∧ ε • T k ∈ RankOneBox (shiftedMat f ε) ∧ ε • T k ∈ L := by
    intro k
    have hTk_le1 : MatLe (T k) (shiftedMat f 1) := by
      intro x y
      rw [hT_sum, Matrix.sum_apply]
      exact Finset.single_le_sum (f := fun k' => T k' x y)
        (fun k' _ => (hT_rk1 k').isNonneg x y) (mem_univ k)
    have hTk_box : T k ∈ RankOneBox (shiftedMat f ε) := by
      refine ⟨hT_rk1 k, fun x y => ?_⟩
      have := hTk_le1 x y
      simp only [shiftedMat] at this ⊢
      linarith
    have hTk_mu1 : mu_k f 1 (T k) = 0 := by
      apply le_antisymm _ (mu_k_nonneg f 1 (hT_rk1 k).isNonneg)
      calc mu_k f 1 (T k) ≤ mu_k f 1 (shiftedMat f 1) :=
            Finset.sum_le_sum fun p _ => hTk_le1 p.1 p.2
        _ = 0 := by rw [mu_k_shiftedMat]; norm_num
    have heTk_box : ε • T k ∈ RankOneBox (shiftedMat f ε) := by
      refine ⟨(hT_rk1 k).smul hε0.le, fun x y => ?_⟩
      have h1 := hTk_box.2 x y
      have h2 := (hT_rk1 k).isNonneg x y
      simp only [Matrix.smul_apply, smul_eq_mul]
      nlinarith
    have heTk_mu1 : mu_k f 1 (ε • T k) = 0 := by rw [mu_k_smul, hTk_mu1, mul_zero]
    exact ⟨hL_Q1 (T k) hTk_box hTk_mu1, heTk_box, hL_Q1 (ε • T k) heTk_box heTk_mu1⟩
  refine ⟨hL_box, fun k => (hTk_mem k).2.1, ?_, ?_⟩
  · have hsum_L :
        (∑ p : Fin n × Bool, if (1 - ε) • L_ia f p.1 p.2 ∈ L then 0 else (1 - ε) • L_ia f p.1 p.2) +
        (∑ p : Fin n × Bool, if (1 - ε) • L_ia f p.1 p.2 ∈ L then (1 - ε) • L_ia f p.1 p.2 else 0) =
        (1 - ε) • sepMat f := by
      rw [← Finset.sum_add_distrib]
      have hite : (∑ p : Fin n × Bool,
            ((if (1 - ε) • L_ia f p.1 p.2 ∈ L then 0 else (1 - ε) • L_ia f p.1 p.2) +
             (if (1 - ε) • L_ia f p.1 p.2 ∈ L then (1 - ε) • L_ia f p.1 p.2 else 0))) =
          ∑ p : Fin n × Bool, (1 - ε) • L_ia f p.1 p.2 :=
        Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
      rw [hite, ← Finset.smul_sum, Fintype.sum_prod_type, ← sepMat_eq_sum_Lia]
    have hsum_T :
        (∑ k : Fin r₁, if ε • T k ∈ L then 0 else ε • T k) +
        (∑ k : Fin r₁, if ε • T k ∈ L then ε • T k else 0) =
        ε • shiftedMat f 1 := by
      rw [← Finset.sum_add_distrib]
      have hite : (∑ k : Fin r₁,
            ((if ε • T k ∈ L then 0 else ε • T k) + (if ε • T k ∈ L then ε • T k else 0))) =
          ∑ k : Fin r₁, ε • T k :=
        Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      rw [hite, ← Finset.smul_sum, ← hT_sum]
    have hPH : P_can + H_can = (1 - ε) • sepMat f + ε • shiftedMat f 1 := by
      simp only [P_can, H_can]
      calc _ = ((∑ p : Fin n × Bool,
                  if (1 - ε) • L_ia f p.1 p.2 ∈ L then 0 else (1 - ε) • L_ia f p.1 p.2) +
                (∑ p : Fin n × Bool,
                  if (1 - ε) • L_ia f p.1 p.2 ∈ L then (1 - ε) • L_ia f p.1 p.2 else 0)) +
               ((∑ k : Fin r₁, if ε • T k ∈ L then 0 else ε • T k) +
                (∑ k : Fin r₁, if ε • T k ∈ L then ε • T k else 0)) := by abel
        _ = (1 - ε) • sepMat f + ε • shiftedMat f 1 := by rw [hsum_L, hsum_T]
    rw [hPH]
    ext x y
    simp only [shiftedMat, sepMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · intro W hα
    have hW_H : matInner W H_can ≤
        (((univ.filter fun p : Fin n × Bool =>
            (1 - ε) • L_ia f p.1 p.2 ∈ L).card : ℝ) + ε * (r₁ : ℝ)) * alphaL L W := by
      simp only [H_can, matInner_add_right, matInner_sum_right]
      have hpart1 : (∑ p : Fin n × Bool,
            matInner W (if (1 - ε) • L_ia f p.1 p.2 ∈ L then (1 - ε) • L_ia f p.1 p.2 else 0)) ≤
          ((univ.filter fun p : Fin n × Bool =>
            (1 - ε) • L_ia f p.1 p.2 ∈ L).card : ℝ) * alphaL L W := by
        calc _ = ∑ p : Fin n × Bool,
                if (1 - ε) • L_ia f p.1 p.2 ∈ L then matInner W ((1 - ε) • L_ia f p.1 p.2) else 0 := by
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp [matInner]
          _ ≤ ∑ p : Fin n × Bool,
                if (1 - ε) • L_ia f p.1 p.2 ∈ L then alphaL L W else 0 := by
              refine Finset.sum_le_sum fun p _ => ?_
              split_ifs with hmem
              · exact matInner_le_alphaL hL_sub hmem W
              · exact le_rfl
          _ = ((univ.filter fun p : Fin n × Bool =>
                (1 - ε) • L_ia f p.1 p.2 ∈ L).card : ℝ) * alphaL L W := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hpart2 : (∑ k : Fin r₁, matInner W (if ε • T k ∈ L then ε • T k else 0)) ≤
          ε * (r₁ : ℝ) * alphaL L W := by
        calc _ = ∑ k : Fin r₁, ε * matInner W (T k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [if_pos (hTk_mem k).2.2, matInner_smul_right]
          _ ≤ ∑ _k : Fin r₁, ε * alphaL L W := by
              refine Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (matInner_le_alphaL hL_sub (hTk_mem k).1 W) hε0.le
          _ = ε * (r₁ : ℝ) * alphaL L W := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      linarith
    have hcard_le : ((univ.filter fun p : Fin n × Bool =>
        (1 - ε) • L_ia f p.1 p.2 ∈ L).card : ℝ) ≤ 2 * (n : ℝ) := by
      have hc : (univ.filter fun p : Fin n × Bool => (1 - ε) • L_ia f p.1 p.2 ∈ L).card ≤
          2 * n := by
        calc _ ≤ (univ : Finset (Fin n × Bool)).card := Finset.card_filter_le _ _
          _ = 2 * n := by simp [Fintype.card_prod, mul_comm]
      exact_mod_cast hc
    have hr1_le : (r₁ : ℝ) ≤ (min (Fintype.card (PosSet f)) (Fintype.card (NegSet f)) : ℝ) := by
      exact_mod_cast shifted1_rkp_le_min f
    have hmin_le : (min (Fintype.card (PosSet f)) (Fintype.card (NegSet f)) : ℝ) ≤
        (2 : ℝ) ^ (n - 1) := by
      exact_mod_cast min_card_pos_neg_le hn f
    exact ⟨(div_le_iff₀ hα).mpr hW_H, by nlinarith, by nlinarith⟩

open Classical in
/-- Theorem 3.3 (scale-invariant variant): given any optimal nonnegative rank-one decomposition
`M(f) - ε_0 J = ∑_{k=1}^{R(f)} U_k` for `ε_0 ∈ (ε, 1]` (which exists by `hasNonnegRankLe_rkp`),
explicitly partitioning `M^ε = ∑_{i,a} (1 - ε/ε_0) L_{i,a} + ∑_k (ε/ε_0) U_k` into `P_can`
(outside `L`) and `H_can` (inside `L`) yields
`⟨W^ε, H_can⟩ / α_L(W^ε) ≤ 2n + (ε / ε_0) rk_+(M(f) - ε_0 J)`. -/
theorem theorem_3_3_scale_invariant {n : ℕ} (f : BoolFunc n)
    {ε ε₀ : ℝ} (hε0 : 0 < ε) (hε_lt : ε < ε₀) (hε₀_le : ε₀ ≤ 1)
    (L : Set (Matrix (PosSet f) (NegSet f) ℝ))
    (hL_sub : L ⊆ RankOneBox (shiftedMat f ε))
    (hscale : ∀ (c : ℝ) (R : Matrix (PosSet f) (NegSet f) ℝ), 0 < c →
      R ∈ RankOneBox (shiftedMat f ε) → (c • R) ∈ RankOneBox (shiftedMat f ε) →
      ((c • R) ∈ L ↔ R ∈ L))
    (U : Fin (rkp (shiftedMat f ε₀)) → Matrix (PosSet f) (NegSet f) ℝ)
    (hU_rk1 : ∀ k, IsNonnegRankOne (U k))
    (hU_sum : shiftedMat f ε₀ = ∑ k, U k) :
    let c₁ : ℝ := 1 - ε / ε₀
    let c₂ : ℝ := ε / ε₀
    let P_can : Matrix (PosSet f) (NegSet f) ℝ :=
      (∑ p : Fin n × Bool, if c₁ • L_ia f p.1 p.2 ∈ L then 0 else c₁ • L_ia f p.1 p.2) +
      (∑ k : Fin (rkp (shiftedMat f ε₀)), if c₂ • U k ∈ L then 0 else c₂ • U k)
    let H_can : Matrix (PosSet f) (NegSet f) ℝ :=
      (∑ p : Fin n × Bool, if c₁ • L_ia f p.1 p.2 ∈ L then c₁ • L_ia f p.1 p.2 else 0) +
      (∑ k : Fin (rkp (shiftedMat f ε₀)), if c₂ • U k ∈ L then c₂ • U k else 0)
    (∀ p : Fin n × Bool, c₁ • L_ia f p.1 p.2 ∈ RankOneBox (shiftedMat f ε)) ∧
    (∀ k : Fin (rkp (shiftedMat f ε₀)), c₂ • U k ∈ RankOneBox (shiftedMat f ε)) ∧
    shiftedMat f ε = P_can + H_can ∧
    ∀ W : Matrix (PosSet f) (NegSet f) ℝ, 0 < alphaL L W →
      matInner W H_can / alphaL L W ≤
        2 * (n : ℝ) + (ε / ε₀) * (rkp (shiftedMat f ε₀) : ℝ) := by
  intro c₁ c₂ P_can H_can
  have hε₀_pos : 0 < ε₀ := lt_trans hε0 hε_lt
  let R_opt := rkp (shiftedMat f ε₀)
  have hc₂_pos : 0 < c₂ := div_pos hε0 hε₀_pos
  have hc₂_lt1 : c₂ < 1 := (div_lt_one hε₀_pos).mpr hε_lt
  have hc₁_pos : 0 < c₁ := by linarith
  have hL_box : ∀ p : Fin n × Bool, c₁ • L_ia f p.1 p.2 ∈ RankOneBox (shiftedMat f ε) := by
    intro p
    refine ⟨(L_ia_isNonnegRankOne f p.1 p.2).smul hc₁_pos.le, fun x y => ?_⟩
    have hL_le_sep : L_ia f p.1 p.2 x y ≤ sepMat f x y := by
      rw [sepMat_eq_sum_Lia]
      simp only [Matrix.sum_apply]
      have hinner : L_ia f p.1 p.2 x y ≤ ∑ a : Bool, L_ia f p.1 a x y :=
        Finset.single_le_sum (f := fun a => L_ia f p.1 a x y)
          (fun a _ => (L_ia_isNonnegRankOne f p.1 a).isNonneg x y) (mem_univ p.2)
      have houter : (∑ a : Bool, L_ia f p.1 a x y) ≤ ∑ i : Fin n, ∑ a : Bool, L_ia f i a x y :=
        Finset.single_le_sum (f := fun i => ∑ a : Bool, L_ia f i a x y)
          (fun i _ => Finset.sum_nonneg fun a _ => (L_ia_isNonnegRankOne f i a).isNonneg x y)
          (mem_univ p.1)
      exact hinner.trans houter
    have hsep_ge1 : (1 : ℝ) ≤ sepMat f x y := by
      simp only [sepMat]
      exact_mod_cast hammingDist_pos_of_pos_neg x y
    have hε_le_c2 : ε ≤ c₂ := by
      dsimp [c₂]; rw [le_div_iff₀ hε₀_pos]; nlinarith
    simp only [Matrix.smul_apply, smul_eq_mul, shiftedMat, sepMat, c₁] at hL_le_sep hsep_ge1 ⊢
    nlinarith
  have hU_box : ∀ k : Fin R_opt,
      U k ∈ RankOneBox (shiftedMat f ε) ∧ c₂ • U k ∈ RankOneBox (shiftedMat f ε) := by
    intro k
    have hUk_box : U k ∈ RankOneBox (shiftedMat f ε) := by
      refine ⟨hU_rk1 k, fun x y => ?_⟩
      have hle0 : U k x y ≤ shiftedMat f ε₀ x y := by
        rw [hU_sum, Matrix.sum_apply]
        exact Finset.single_le_sum (f := fun k' => U k' x y)
          (fun k' _ => (hU_rk1 k').isNonneg x y) (mem_univ k)
      simp only [shiftedMat] at hle0 ⊢
      linarith
    refine ⟨hUk_box, ⟨(hU_rk1 k).smul hc₂_pos.le, fun x y => ?_⟩⟩
    have h1 := hUk_box.2 x y
    have h2 := (hU_rk1 k).isNonneg x y
    simp only [Matrix.smul_apply, smul_eq_mul]
    nlinarith
  refine ⟨hL_box, fun k => (hU_box k).2, ?_, ?_⟩
  · have hsum_L :
        (∑ p : Fin n × Bool, if c₁ • L_ia f p.1 p.2 ∈ L then 0 else c₁ • L_ia f p.1 p.2) +
        (∑ p : Fin n × Bool, if c₁ • L_ia f p.1 p.2 ∈ L then c₁ • L_ia f p.1 p.2 else 0) =
        c₁ • sepMat f := by
      rw [← Finset.sum_add_distrib]
      have hite : (∑ p : Fin n × Bool,
            ((if c₁ • L_ia f p.1 p.2 ∈ L then 0 else c₁ • L_ia f p.1 p.2) +
             (if c₁ • L_ia f p.1 p.2 ∈ L then c₁ • L_ia f p.1 p.2 else 0))) =
          ∑ p : Fin n × Bool, c₁ • L_ia f p.1 p.2 :=
        Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
      rw [hite, ← Finset.smul_sum, Fintype.sum_prod_type, ← sepMat_eq_sum_Lia]
    have hsum_U :
        (∑ k : Fin R_opt, if c₂ • U k ∈ L then 0 else c₂ • U k) +
        (∑ k : Fin R_opt, if c₂ • U k ∈ L then c₂ • U k else 0) =
        c₂ • shiftedMat f ε₀ := by
      rw [← Finset.sum_add_distrib]
      have hite : (∑ k : Fin R_opt,
            ((if c₂ • U k ∈ L then 0 else c₂ • U k) + (if c₂ • U k ∈ L then c₂ • U k else 0))) =
          ∑ k : Fin R_opt, c₂ • U k :=
        Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      rw [hite, ← Finset.smul_sum, ← hU_sum]
    have hPH : P_can + H_can = c₁ • sepMat f + c₂ • shiftedMat f ε₀ := by
      simp only [P_can, H_can]
      calc _ = ((∑ p : Fin n × Bool, if c₁ • L_ia f p.1 p.2 ∈ L then 0 else c₁ • L_ia f p.1 p.2) +
                (∑ p : Fin n × Bool, if c₁ • L_ia f p.1 p.2 ∈ L then c₁ • L_ia f p.1 p.2 else 0)) +
               ((∑ k : Fin R_opt, if c₂ • U k ∈ L then 0 else c₂ • U k) +
                (∑ k : Fin R_opt, if c₂ • U k ∈ L then c₂ • U k else 0)) := by abel
        _ = c₁ • sepMat f + c₂ • shiftedMat f ε₀ := by rw [hsum_L, hsum_U]
    rw [hPH]
    ext x y
    simp only [shiftedMat, sepMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c₁, c₂]
    field_simp [hε₀_pos.ne']
    ring
  · intro W hα
    rw [div_le_iff₀ hα]
    simp only [H_can, matInner_add_right, matInner_sum_right]
    have hpart1 : (∑ p : Fin n × Bool,
          matInner W (if c₁ • L_ia f p.1 p.2 ∈ L then c₁ • L_ia f p.1 p.2 else 0)) ≤
        2 * (n : ℝ) * alphaL L W := by
      calc _ ≤ ∑ _p : Fin n × Bool, alphaL L W := by
            refine Finset.sum_le_sum fun p _ => ?_
            split_ifs with hmem
            · exact matInner_le_alphaL hL_sub hmem W
            · simp [matInner]; exact hα.le
        _ = 2 * (n : ℝ) * alphaL L W := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
    have hpart2 : (∑ k : Fin R_opt, matInner W (if c₂ • U k ∈ L then c₂ • U k else 0)) ≤
        c₂ * (R_opt : ℝ) * alphaL L W := by
      calc _ ≤ ∑ _k : Fin R_opt, c₂ * alphaL L W := by
            refine Finset.sum_le_sum fun k _ => ?_
            split_ifs with hmem
            · have hUk_mem : U k ∈ L :=
                (hscale c₂ (U k) hc₂_pos (hU_box k).1 (hU_box k).2).mp hmem
              rw [matInner_smul_right]
              exact mul_le_mul_of_nonneg_left (matInner_le_alphaL hL_sub hUk_mem W) hc₂_pos.le
            · simp [matInner]
              exact mul_nonneg hc₂_pos.le hα.le
        _ = c₂ * (R_opt : ℝ) * alphaL L W := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith

end BarrierNotes
