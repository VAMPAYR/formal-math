import BarrierNotes.ShiftedMatrix

/-!
# Theorem 3.4 & Proposition 3.6: Unbounded `μ_k/μ_1` Ratio, Sharp `H_τ = 0` Thresholds,
# `(r+2)`-Term Perturbation, and Fixed-`ε = 1` Caps

This module formalizes:
- Theorem 3.4(1) (`theorem_3_4_part1_unbounded`): explicit rank-one family `R_η` (handling all
  three support-coincidence cases) proving `μ_k(R_η)/μ_1(R_η) → +∞` as `η → 0^+`;
- Theorem 3.4(2) (`theorem_3_4_part2_thresholds_and_deficit`): sharp necessary thresholds
  `τ_mass^*(ε) ≤ |Q_1|/(|A||B|)` and `τ_k^*(ε)`, converse `μ_k(H_τ) > 0` for `τ > τ_k^*(ε)`,
  and algebraic deficit `μ_k(H_{τ_0}) ≥ ε(k-1)|Q_k|` at `τ_0 = |Q_1|/(k|Q_k|)`;
- Theorem 3.4(3) (`theorem_3_4_part3_rplus2_identity`, `theorem_3_4_part3_l1_scaling`,
  `theorem_3_4_part3_linf_scaling`): exact `(r+2)`-term algebraic identity (Eq. (3.3)),
  remainder bounds in `[δ/8, δ/2]`, `r`-independent `ℓ_1` scaling, and `ℓ_∞` scaling;
- Proposition 3.6(1) (`proposition_3_6_part1_eps1_witness`): explicit `2n(n-1)` indicator
  decomposition capping every `Q_{≥2}`-nonnegative `W^1` at `2n(n-1)`;
- Proposition 3.6(2) (`proposition_3_6_part2_fooling_set`): degree-`n` hypercube double
  counting proving every fooling set on `M(f) - J` has size `K ≤ 2n + 1`.
-/

open scoped BigOperators
open Finset

namespace BarrierNotes

/-! ## Helper: Rank Equal to One for Nonzero Nonnegative Outer Products -/

lemma rank_vecMulVec_eq_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (u : α → ℝ) (v : β → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    {x₀ : α} {y₀ : β} (hne : u x₀ * v y₀ ≠ 0) :
    (Matrix.vecMulVec u v).rank = 1 := by
  have hle : (Matrix.vecMulVec u v).rank ≤ 1 :=
    ((isNonnegRankOne_iff_rank_le_one (Matrix.vecMulVec u v)).mp ⟨u, v, hu, hv, rfl⟩).2
  have hge : 1 ≤ (Matrix.vecMulVec u v).rank := by
    unfold Matrix.rank
    have hmem : (fun x => u x * v y₀) ∈ LinearMap.range (Matrix.vecMulVec u v).mulVecLin := by
      refine ⟨Pi.single y₀ 1, ?_⟩
      ext x
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply]
    have hne_vec : (fun x => u x * v y₀) ≠ 0 := fun h => hne (congrFun h x₀)
    have hspan : Submodule.span ℝ {(fun x => u x * v y₀)} ≤
        LinearMap.range (Matrix.vecMulVec u v).mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    calc 1 = Module.finrank ℝ (Submodule.span ℝ {(fun x => u x * v y₀)}) :=
          (finrank_span_singleton hne_vec).symm
      _ ≤ Module.finrank ℝ (LinearMap.range (Matrix.vecMulVec u v).mulVecLin) :=
          Submodule.finrank_mono hspan
  omega

/-! ## Theorem 3.4(1): Unbounded `μ_k(R) / μ_1(R)` Ratio on `M^ε` -/

/-- Theorem 3.4(1): for every `ε ∈ (0, 1)` and `k ≥ 2` with `Q_k ≠ ∅`,
`sup {μ_k(R) / μ_1(R) : 0 ≤ R ≤ M^ε, rank R = 1, μ_1(R) > 0} = +∞`. -/
theorem theorem_3_4_part1_unbounded {n k : ℕ} (_hn : 2 ≤ n) (hk : 2 ≤ k)
    (f : BoolFunc n) (hf : IsNonconstant f) {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε < 1)
    (hQk : (Q_k f k).Nonempty) :
    ∀ M : ℝ, ∃ R ∈ RankOneBox (shiftedMat f ε),
      R.rank = 1 ∧ 0 < mu_k f 1 R ∧ M < mu_k f k R / mu_k f 1 R := by
  intro M
  obtain ⟨⟨xStar, yStar⟩, hStar⟩ := hQk
  obtain ⟨⟨x0, y0⟩, h0⟩ := nonconstant_Q1_nonempty hf
  simp only [Q_k, mem_filter, mem_univ, true_and] at hStar h0
  have h1mε : 0 < 1 - ε := by linarith
  have hk_val : (1 : ℝ) ≤ (hammingDist xStar.1 yStar.1 : ℝ) - ε := by
    rw [hStar]
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpair_ne : (xStar, yStar) ≠ (x0, y0) := by
    intro h
    have hx : xStar = x0 := congrArg Prod.fst h
    have hy : yStar = y0 := congrArg Prod.snd h
    rw [hx, hy, h0] at hStar
    omega
  by_cases hx : xStar = x0
  · -- Case 2: shared row `x* = x0`, so `y* ≠ y0`.
    have hy : yStar ≠ y0 := fun h => hpair_ne (Prod.ext hx h)
    let B : ℝ := max M 1 + 1
    have hB_pos : 0 < B := by positivity
    let η : ℝ := min (1 - ε) (1 / B)
    have hη_pos : 0 < η := lt_min h1mε (div_pos one_pos hB_pos)
    have hη_le1 : η ≤ 1 - ε := min_le_left _ _
    have hη_leB : η ≤ 1 / B := min_le_right _ _
    let u : PosSet f → ℝ := fun x => if x = xStar then 1 else 0
    let v : NegSet f → ℝ := fun y => (if y = yStar then 1 else 0) + (if y = y0 then η else 0)
    let R : Matrix (PosSet f) (NegSet f) ℝ := Matrix.vecMulVec u v
    have hu : ∀ x, 0 ≤ u x := fun x => by dsimp [u]; split_ifs <;> norm_num
    have hv : ∀ y, 0 ≤ v y := fun y => by
      dsimp [v]; apply add_nonneg <;> split_ifs <;> linarith
    have hbox : R ∈ RankOneBox (shiftedMat f ε) := by
      refine ⟨⟨u, v, hu, hv, rfl⟩, fun x y => ?_⟩
      simp only [R, Matrix.vecMulVec_apply, u, v, shiftedMat]
      have hd : (1 : ℝ) ≤ (hammingDist x.1 y.1 : ℝ) := by
        exact_mod_cast hammingDist_pos_of_pos_neg x y
      by_cases hx' : x = xStar
      · subst hx'
        by_cases hy1 : y = yStar
        · subst hy1; simp [hy]; exact hk_val
        · by_cases hy2 : y = y0
          · subst hy2; simp [hy1]; linarith
          · simp [hy1, hy2]; linarith
      · simp [hx']; linarith
    have hrk : R.rank = 1 :=
      rank_vecMulVec_eq_one u v hu hv (x₀ := xStar) (y₀ := yStar) (by simp [u, v, hy])
    have hmu_k_ge : 1 ≤ mu_k f k R := by
      have hmem : (xStar, yStar) ∈ Q_k f k := by simp [Q_k, hStar]
      calc (1 : ℝ) = R xStar yStar := by simp [R, Matrix.vecMulVec_apply, u, v, hy]
        _ ≤ mu_k f k R :=
          Finset.single_le_sum (f := fun p : PosSet f × NegSet f => R p.1 p.2)
            (fun p _ => hbox.1.isNonneg p.1 p.2) hmem
    have hmu1_ge : η ≤ mu_k f 1 R := by
      have hmem : (x0, y0) ∈ Q_k f 1 := by simp [Q_k, h0]
      calc η = R x0 y0 := by simp [R, Matrix.vecMulVec_apply, u, v, hx, hy.symm]
        _ ≤ mu_k f 1 R :=
          Finset.single_le_sum (f := fun p : PosSet f × NegSet f => R p.1 p.2)
            (fun p _ => hbox.1.isNonneg p.1 p.2) hmem
    have hmu1_le : mu_k f 1 R ≤ η := by
      have hl1 : l1Norm R = 1 + η := by
        rw [l1Norm_of_nonneg hbox.1.isNonneg]
        simp only [R, Matrix.vecMulVec_apply, ← Finset.mul_sum, ← Finset.sum_mul, u, v]
        simp [Finset.sum_add_distrib]
      have hnot : (xStar, yStar) ∉ Q_k f 1 := by
        simp [Q_k, hStar]; omega
      have hsum_add : mu_k f 1 R + R xStar yStar ≤ l1Norm R := by
        rw [l1Norm_of_nonneg hbox.1.isNonneg, ← Fintype.sum_prod_type (fun p : PosSet f × NegSet f => R p.1 p.2)]
        have hsub : insert (xStar, yStar) (Q_k f 1) ⊆ univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => hbox.1.isNonneg p.1 p.2)
        rw [Finset.sum_insert hnot] at hle
        unfold mu_k; linarith
      have hRstar : R xStar yStar = 1 := by simp [R, Matrix.vecMulVec_apply, u, v, hy]
      linarith
    have hmu1_pos : 0 < mu_k f 1 R := lt_of_lt_of_le hη_pos hmu1_ge
    refine ⟨R, hbox, hrk, hmu1_pos, ?_⟩
    rw [lt_div_iff₀ hmu1_pos]
    have hBM : M < B := by dsimp [B]; linarith [le_max_left M 1]
    have hηB : η * B ≤ 1 := (le_div_iff₀ hB_pos).mp hη_leB
    nlinarith
  · by_cases hy : yStar = y0
    · -- Case 3: shared column `y* = y0`, so `x* ≠ x0`.
      let B : ℝ := max M 1 + 1
      have hB_pos : 0 < B := by positivity
      let η : ℝ := min (1 - ε) (1 / B)
      have hη_pos : 0 < η := lt_min h1mε (div_pos one_pos hB_pos)
      have hη_le1 : η ≤ 1 - ε := min_le_left _ _
      have hη_leB : η ≤ 1 / B := min_le_right _ _
      let u : PosSet f → ℝ := fun x => (if x = xStar then 1 else 0) + (if x = x0 then η else 0)
      let v : NegSet f → ℝ := fun y => if y = yStar then 1 else 0
      let R : Matrix (PosSet f) (NegSet f) ℝ := Matrix.vecMulVec u v
      have hu : ∀ x, 0 ≤ u x := fun x => by
        dsimp [u]; apply add_nonneg <;> split_ifs <;> linarith
      have hv : ∀ y, 0 ≤ v y := fun y => by dsimp [v]; split_ifs <;> norm_num
      have hbox : R ∈ RankOneBox (shiftedMat f ε) := by
        refine ⟨⟨u, v, hu, hv, rfl⟩, fun x y => ?_⟩
        simp only [R, Matrix.vecMulVec_apply, u, v, shiftedMat]
        have hd : (1 : ℝ) ≤ (hammingDist x.1 y.1 : ℝ) := by
          exact_mod_cast hammingDist_pos_of_pos_neg x y
        by_cases hy' : y = yStar
        · subst hy'
          by_cases hx1 : x = xStar
          · subst hx1; simp [hx]; exact hk_val
          · by_cases hx2 : x = x0
            · subst hx2; simp [hx1]; linarith
            · simp [hx1, hx2]; linarith
        · simp [hy']; linarith
      have hrk : R.rank = 1 :=
        rank_vecMulVec_eq_one u v hu hv (x₀ := xStar) (y₀ := yStar) (by simp [u, v, hx])
      have hmu_k_ge : 1 ≤ mu_k f k R := by
        have hmem : (xStar, yStar) ∈ Q_k f k := by simp [Q_k, hStar]
        calc (1 : ℝ) = R xStar yStar := by simp [R, Matrix.vecMulVec_apply, u, v, hx]
          _ ≤ mu_k f k R :=
            Finset.single_le_sum (f := fun p : PosSet f × NegSet f => R p.1 p.2)
              (fun p _ => hbox.1.isNonneg p.1 p.2) hmem
      have hmu1_ge : η ≤ mu_k f 1 R := by
        have hmem : (x0, y0) ∈ Q_k f 1 := by simp [Q_k, h0]
        calc η = R x0 y0 := by simp [R, Matrix.vecMulVec_apply, u, v, Ne.symm hx, hy]
          _ ≤ mu_k f 1 R :=
            Finset.single_le_sum (f := fun p : PosSet f × NegSet f => R p.1 p.2)
              (fun p _ => hbox.1.isNonneg p.1 p.2) hmem
      have hmu1_le : mu_k f 1 R ≤ η := by
        have hl1 : l1Norm R = 1 + η := by
          rw [l1Norm_of_nonneg hbox.1.isNonneg]
          simp only [R, Matrix.vecMulVec_apply, ← Finset.mul_sum, ← Finset.sum_mul, u, v]
          simp [Finset.sum_add_distrib]
        have hnot : (xStar, yStar) ∉ Q_k f 1 := by simp [Q_k, hStar]; omega
        have hsum_add : mu_k f 1 R + R xStar yStar ≤ l1Norm R := by
          rw [l1Norm_of_nonneg hbox.1.isNonneg, ← Fintype.sum_prod_type (fun p : PosSet f × NegSet f => R p.1 p.2)]
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ (insert (xStar, yStar) (Q_k f 1)))
            (fun p _ _ => hbox.1.isNonneg p.1 p.2)
          rw [Finset.sum_insert hnot] at hle
          unfold mu_k; linarith
        have hRstar : R xStar yStar = 1 := by simp [R, Matrix.vecMulVec_apply, u, v, hx]
        linarith
      have hmu1_pos : 0 < mu_k f 1 R := lt_of_lt_of_le hη_pos hmu1_ge
      refine ⟨R, hbox, hrk, hmu1_pos, ?_⟩
      rw [lt_div_iff₀ hmu1_pos]
      have hBM : M < B := by dsimp [B]; linarith [le_max_left M 1]
      have hηB : η * B ≤ 1 := (le_div_iff₀ hB_pos).mp hη_leB
      nlinarith
    · -- Case 1: disjoint coordinates `x* ≠ x0` and `y* ≠ y0`.
      let B : ℝ := max M 1 + 1
      have hB_pos : 0 < B := by positivity
      let η : ℝ := min (1 - ε) (1 / (3 * B))
      have hη_pos : 0 < η := lt_min h1mε (div_pos one_pos (by positivity))
      have hη_le1 : η ≤ 1 - ε := min_le_left _ _
      have hη_lt1 : η < 1 := by linarith
      have hη_leB : η ≤ 1 / (3 * B) := min_le_right _ _
      let u : PosSet f → ℝ := fun x => (if x = xStar then 1 else 0) + (if x = x0 then η else 0)
      let v : NegSet f → ℝ := fun y => (if y = yStar then 1 else 0) + (if y = y0 then η else 0)
      let R : Matrix (PosSet f) (NegSet f) ℝ := Matrix.vecMulVec u v
      have hu : ∀ x, 0 ≤ u x := fun x => by
        dsimp [u]; apply add_nonneg <;> split_ifs <;> linarith
      have hv : ∀ y, 0 ≤ v y := fun y => by
        dsimp [v]; apply add_nonneg <;> split_ifs <;> linarith
      have hbox : R ∈ RankOneBox (shiftedMat f ε) := by
        refine ⟨⟨u, v, hu, hv, rfl⟩, fun x y => ?_⟩
        simp only [R, Matrix.vecMulVec_apply, u, v, shiftedMat]
        have hd : (1 : ℝ) ≤ (hammingDist x.1 y.1 : ℝ) := by
          exact_mod_cast hammingDist_pos_of_pos_neg x y
        by_cases hx1 : x = xStar
        · subst hx1
          by_cases hy1 : y = yStar
          · subst hy1; simp [hx, hy]; exact hk_val
          · by_cases hy2 : y = y0
            · subst hy2; simp [hx, hy1]; linarith
            · simp [hx, hy1, hy2]; linarith
        · by_cases hx2 : x = x0
          · subst hx2
            by_cases hy1 : y = yStar
            · subst hy1; simp [hx1, hy]; linarith
            · by_cases hy2 : y = y0
              · subst hy2; simp [hx1, hy1]; nlinarith
              · simp [hx1, hy1, hy2]; linarith
          · simp [hx1, hx2]; linarith
      have hrk : R.rank = 1 :=
        rank_vecMulVec_eq_one u v hu hv (x₀ := xStar) (y₀ := yStar) (by simp [u, v, hx, hy])
      have hmu_k_ge : 1 ≤ mu_k f k R := by
        have hmem : (xStar, yStar) ∈ Q_k f k := by simp [Q_k, hStar]
        calc (1 : ℝ) = R xStar yStar := by simp [R, Matrix.vecMulVec_apply, u, v, hx, hy]
          _ ≤ mu_k f k R :=
            Finset.single_le_sum (f := fun p : PosSet f × NegSet f => R p.1 p.2)
              (fun p _ => hbox.1.isNonneg p.1 p.2) hmem
      have hmu1_ge : η ^ 2 ≤ mu_k f 1 R := by
        have hmem : (x0, y0) ∈ Q_k f 1 := by simp [Q_k, h0]
        calc η ^ 2 = R x0 y0 := by
              simp [R, Matrix.vecMulVec_apply, u, v, Ne.symm hx, Ne.symm hy, sq]
          _ ≤ mu_k f 1 R :=
            Finset.single_le_sum (f := fun p : PosSet f × NegSet f => R p.1 p.2)
              (fun p _ => hbox.1.isNonneg p.1 p.2) hmem
      have hmu1_le : mu_k f 1 R ≤ 3 * η := by
        have hl1 : l1Norm R = (1 + η) * (1 + η) := by
          rw [l1Norm_of_nonneg hbox.1.isNonneg]
          simp only [R, Matrix.vecMulVec_apply, ← Finset.mul_sum, ← Finset.sum_mul, u, v]
          simp [Finset.sum_add_distrib]
        have hnot : (xStar, yStar) ∉ Q_k f 1 := by simp [Q_k, hStar]; omega
        have hsum_add : mu_k f 1 R + R xStar yStar ≤ l1Norm R := by
          rw [l1Norm_of_nonneg hbox.1.isNonneg, ← Fintype.sum_prod_type (fun p : PosSet f × NegSet f => R p.1 p.2)]
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ (insert (xStar, yStar) (Q_k f 1)))
            (fun p _ _ => hbox.1.isNonneg p.1 p.2)
          rw [Finset.sum_insert hnot] at hle
          unfold mu_k; linarith
        have hRstar : R xStar yStar = 1 := by simp [R, Matrix.vecMulVec_apply, u, v, hx, hy]
        nlinarith
      have hmu1_pos : 0 < mu_k f 1 R := lt_of_lt_of_le (sq_pos_of_pos hη_pos) hmu1_ge
      refine ⟨R, hbox, hrk, hmu1_pos, ?_⟩
      rw [lt_div_iff₀ hmu1_pos]
      have hBM : M < B := by dsimp [B]; linarith [le_max_left M 1]
      have h3ηB : η * (3 * B) ≤ 1 := (le_div_iff₀ (by positivity)).mp hη_leB
      nlinarith

/-! ## Theorem 3.4(2): Sharp `H_τ = 0` Thresholds and Algebraic Deficit Recovery -/

noncomputable def tauMassStar {n : ℕ} (f : BoolFunc n) (ε : ℝ) : ℝ :=
  (1 - ε) * ((Q_k f 1).card : ℝ) / l1Norm (shiftedMat f ε)

noncomputable def tauKStar {n : ℕ} (f : BoolFunc n) (ε : ℝ) (k : ℕ) : ℝ :=
  (1 - ε) * ((Q_k f 1).card : ℝ) / (((k : ℝ) - ε) * ((Q_k f k).card : ℝ))

lemma tauMassStar_le {n : ℕ} (f : BoolFunc n) (hf : IsNonconstant f)
    {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    tauMassStar f ε ≤ ((Q_k f 1).card : ℝ) /
      ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ)) := by
  unfold tauMassStar
  have hA_pos : (0 : ℝ) < Fintype.card (PosSet f) := by
    haveI := hf.nonempty_pos; exact_mod_cast Fintype.card_pos (α := PosSet f)
  have hB_pos : (0 : ℝ) < Fintype.card (NegSet f) := by
    haveI := hf.nonempty_neg; exact_mod_cast Fintype.card_pos (α := NegSet f)
  by_cases h1 : ε = 1
  · subst h1; simp only [sub_self, zero_mul, zero_div]; positivity
  · have h1mε : 0 < 1 - ε := by linarith [lt_of_le_of_ne hε1 h1]
    have hl1_ge : (1 - ε) * ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ)) ≤
        l1Norm (shiftedMat f ε) := by
      rw [l1Norm_of_nonneg (shiftedMat_nonneg_of_le_one f hε1)]
      calc (1 - ε) * ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ))
          = ∑ _x : PosSet f, ∑ _y : NegSet f, (1 - ε) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ x : PosSet f, ∑ y : NegSet f, shiftedMat f ε x y := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            simp only [shiftedMat]
            have hd : (1 : ℝ) ≤ (hammingDist x.1 y.1 : ℝ) := by
              exact_mod_cast hammingDist_pos_of_pos_neg x y
            linarith
    have hl1_pos : 0 < l1Norm (shiftedMat f ε) := lt_of_lt_of_le (by positivity) hl1_ge
    rw [div_le_div_iff₀ hl1_pos (mul_pos hA_pos hB_pos)]
    have hq1_nn : (0 : ℝ) ≤ ((Q_k f 1).card : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Theorem 3.4(2): sharp necessary thresholds, converse `μ_k(H_τ) > 0`, and Part's deficit bound. -/
theorem theorem_3_4_part2_thresholds_and_deficit {n k : ℕ} (_hn : 2 ≤ n) (hk : 2 ≤ k)
    (f : BoolFunc n) (hf : IsNonconstant f) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hQk : (Q_k f k).Nonempty) :
    -- (a) Threshold bound `τ_mass^*(ε) ≤ |Q_1| / (|A||B|)`
    tauMassStar f ε ≤ ((Q_k f 1).card : ℝ) /
      ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ)) ∧
    -- (b) Necessary `H_τ = 0` ceiling under `τ_mass`
    (∀ (m : ℕ) (R : Fin m → Matrix (PosSet f) (NegSet f) ℝ) (τ : ℝ),
      (∀ j, IsNonneg (R j)) →
      shiftedMat f ε = ∑ j, R j →
      (∀ j, τ * l1Norm (R j) ≤ mu_k f 1 (R j)) →
      τ ≤ tauMassStar f ε) ∧
    -- (c) Necessary `H_τ = 0` ceiling under `τ_k`
    (∀ (m : ℕ) (R : Fin m → Matrix (PosSet f) (NegSet f) ℝ) (τ : ℝ),
      (∀ j, IsNonneg (R j)) →
      shiftedMat f ε = ∑ j, R j →
      (∀ j, τ * mu_k f k (R j) ≤ mu_k f 1 (R j)) →
      τ ≤ tauKStar f ε k) ∧
    -- (d) Converse `μ_k(H_τ) > 0` for any `τ > τ_k^*(ε)`
    (∀ (P H : Matrix (PosSet f) (NegSet f) ℝ) (τ : ℝ),
      IsNonneg P → IsNonneg H → shiftedMat f ε = P + H →
      0 < τ → tauKStar f ε k < τ →
      τ * mu_k f k P ≤ mu_k f 1 P →
      mu_k f k P ≤ ((1 - ε) / τ) * ((Q_k f 1).card : ℝ) ∧
      0 < ((k : ℝ) - ε) * ((Q_k f k).card : ℝ) - ((1 - ε) / τ) * ((Q_k f 1).card : ℝ) ∧
      ((k : ℝ) - ε) * ((Q_k f k).card : ℝ) - ((1 - ε) / τ) * ((Q_k f 1).card : ℝ) ≤ mu_k f k H) ∧
    -- (e) Algebraic deficit at `τ_0 = |Q_1| / (k |Q_k|)`
    (∀ (P H : Matrix (PosSet f) (NegSet f) ℝ),
      IsNonneg P → IsNonneg H → shiftedMat f ε = P + H →
      (((Q_k f 1).card : ℝ) / ((k : ℝ) * ((Q_k f k).card : ℝ))) * mu_k f k P ≤ mu_k f 1 P →
      ε * ((k : ℝ) - 1) * ((Q_k f k).card : ℝ) ≤ mu_k f k H) := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hQk_pos : (0 : ℝ) < ((Q_k f k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hQk
  have hQ1_pos : (0 : ℝ) < ((Q_k f 1).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (nonconstant_Q1_nonempty hf)
  have hke_pos : 0 < (k : ℝ) - ε := by linarith
  have hsh_nn : IsNonneg (shiftedMat f ε) := shiftedMat_nonneg_of_le_one f hε1
  have hl1_pos : 0 < l1Norm (shiftedMat f ε) := by
    have hge := mu_k_le_l1Norm f k hsh_nn
    rw [mu_k_shiftedMat] at hge
    exact lt_of_lt_of_le (mul_pos hke_pos hQk_pos) hge
  refine ⟨tauMassStar_le f hf hε0 hε1, ?_, ?_, ?_, ?_⟩
  · intro m R τ hR_nn hsum hτ
    unfold tauMassStar
    rw [le_div_iff₀ hl1_pos]
    have hmu1 : mu_k f 1 (shiftedMat f ε) = (1 - ε) * ((Q_k f 1).card : ℝ) := by
      simpa using mu_k_shiftedMat f 1 ε
    rw [← hmu1, hsum, mu_k_sum]
    have hl1_eq : l1Norm (∑ j : Fin m, R j) = ∑ j : Fin m, l1Norm (R j) := by
      rw [l1Norm_of_nonneg (fun x y => by
        rw [Matrix.sum_apply]; exact Finset.sum_nonneg fun j _ => hR_nn j x y)]
      simp_rw [fun j => l1Norm_of_nonneg (hR_nn j)]
      simp only [Matrix.sum_apply]
      trans (∑ x : PosSet f, ∑ j : Fin m, ∑ y : NegSet f, R j x y)
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hl1_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hτ j
  · intro m R τ hR_nn hsum hτ
    unfold tauKStar
    rw [le_div_iff₀ (mul_pos hke_pos hQk_pos)]
    have hmu1 : mu_k f 1 (shiftedMat f ε) = (1 - ε) * ((Q_k f 1).card : ℝ) := by
      simpa using mu_k_shiftedMat f 1 ε
    have hmuk : mu_k f k (shiftedMat f ε) = ((k : ℝ) - ε) * ((Q_k f k).card : ℝ) :=
      mu_k_shiftedMat f k ε
    rw [← hmu1, ← hmuk, hsum, mu_k_sum, mu_k_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hτ j
  · intro P H τ hP hH hsum hτ_pos hτ_gt hPτ
    have hmu1_P : mu_k f 1 P ≤ (1 - ε) * ((Q_k f 1).card : ℝ) := by
      have h1 : mu_k f 1 P + mu_k f 1 H = (1 - ε) * ((Q_k f 1).card : ℝ) := by
        rw [← mu_k_add, ← hsum, mu_k_shiftedMat]; norm_num
      linarith [mu_k_nonneg f 1 hH]
    have hmuk_P : mu_k f k P ≤ ((1 - ε) / τ) * ((Q_k f 1).card : ℝ) := by
      have h1 : τ * mu_k f k P ≤ (1 - ε) * ((Q_k f 1).card : ℝ) := le_trans hPτ hmu1_P
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ_pos]
      linarith
    have hmuk_sum : mu_k f k P + mu_k f k H = ((k : ℝ) - ε) * ((Q_k f k).card : ℝ) := by
      rw [← mu_k_add, ← hsum, mu_k_shiftedMat]
    have hstrict : 0 < ((k : ℝ) - ε) * ((Q_k f k).card : ℝ) -
        ((1 - ε) / τ) * ((Q_k f 1).card : ℝ) := by
      unfold tauKStar at hτ_gt
      have h1 := (div_lt_iff₀ (mul_pos hke_pos hQk_pos)).mp hτ_gt
      have h2 : ((1 - ε) / τ) * ((Q_k f 1).card : ℝ) < ((k : ℝ) - ε) * ((Q_k f k).card : ℝ) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hτ_pos]
        linarith
      linarith
    exact ⟨hmuk_P, hstrict, by linarith⟩
  · intro P H hP hH hsum hPτ0
    let τ₀ : ℝ := ((Q_k f 1).card : ℝ) / ((k : ℝ) * ((Q_k f k).card : ℝ))
    have hτ₀_pos : 0 < τ₀ := div_pos hQ1_pos (by positivity)
    have hmu1_P : mu_k f 1 P ≤ (1 - ε) * ((Q_k f 1).card : ℝ) := by
      have h1 : mu_k f 1 P + mu_k f 1 H = (1 - ε) * ((Q_k f 1).card : ℝ) := by
        rw [← mu_k_add, ← hsum, mu_k_shiftedMat]; norm_num
      linarith [mu_k_nonneg f 1 hH]
    have hmuk_P : mu_k f k P ≤ (1 - ε) * (k : ℝ) * ((Q_k f k).card : ℝ) := by
      have h1 : τ₀ * mu_k f k P ≤ (1 - ε) * ((Q_k f 1).card : ℝ) := le_trans hPτ0 hmu1_P
      have h2 : mu_k f k P ≤ (1 - ε) * ((Q_k f 1).card : ℝ) / τ₀ := by
        rw [le_div_iff₀ hτ₀_pos]; linarith
      have hsimp : (1 - ε) * ((Q_k f 1).card : ℝ) / τ₀ =
          (1 - ε) * (k : ℝ) * ((Q_k f k).card : ℝ) := by
        dsimp only [τ₀]; field_simp [hQ1_pos.ne', hQk_pos.ne']
      linarith
    have hmuk_sum : mu_k f k P + mu_k f k H = ((k : ℝ) - ε) * ((Q_k f k).card : ℝ) := by
      rw [← mu_k_add, ← hsum, mu_k_shiftedMat]
    nlinarith

/-! ## Theorem 3.4(3): Exact `(r+2)`-Term Perturbation Identity and `ℓ_1`/`ℓ_∞` Scalings -/

/-- Exact `(r+2)`-term algebraic perturbation identity (Eq. (3.3)) and remainder bounds. -/
theorem theorem_3_4_part3_rplus2_identity {n r : ℕ} (f : BoolFunc n)
    {ε₀ ε : ℝ} (_hε₀ : ε₀ ≤ 1) (hε_lt : ε < ε₀)
    (u : Fin r → PosSet f → ℝ) (v : Fin r → NegSet f → ℝ)
    (hu : ∀ j x, 0 ≤ u j x) (hv : ∀ j y, 0 ≤ v j y)
    (hdecomp : shiftedMat f ε₀ = ∑ j : Fin r, Matrix.vecMulVec (u j) (v j))
    (α β : Fin r → ℝ) (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j)
    (hV : ∀ y, (∑ j : Fin r, α j * v j y) ≤ (ε₀ - ε) / 4)
    (hU : ∀ x, (∑ j : Fin r, β j * u j x) ≤ (ε₀ - ε) / 4)
    (hs : (∑ j : Fin r, α j * β j) ≤ (ε₀ - ε) / 4) :
    let δ := ε₀ - ε
    let s := ∑ j : Fin r, α j * β j
    let V_α : NegSet f → ℝ := fun y => ∑ j : Fin r, α j * v j y
    let U_β : PosSet f → ℝ := fun x => ∑ j : Fin r, β j * u j x
    let R_pert : Fin r → Matrix (PosSet f) (NegSet f) ℝ :=
      fun j => Matrix.vecMulVec (fun x => u j x + α j) (fun y => v j y + β j)
    let R_rem1 : Matrix (PosSet f) (NegSet f) ℝ :=
      Matrix.vecMulVec (fun _ => 1) (fun y => (δ - s) / 2 - V_α y)
    let R_rem2 : Matrix (PosSet f) (NegSet f) ℝ :=
      Matrix.vecMulVec (fun x => (δ - s) / 2 - U_β x) (fun _ => 1)
    shiftedMat f ε = (∑ j : Fin r, R_pert j) + R_rem1 + R_rem2 ∧
    (∀ y, δ / 8 ≤ (δ - s) / 2 - V_α y ∧ (δ - s) / 2 - V_α y ≤ δ / 2) ∧
    (∀ x, δ / 8 ≤ (δ - s) / 2 - U_β x ∧ (δ - s) / 2 - U_β x ≤ δ / 2) ∧
    (∀ j, IsNonnegRankOne (R_pert j)) ∧
    IsNonnegRankOne R_rem1 ∧
    IsNonnegRankOne R_rem2 := by
  intro δ s V_α U_β R_pert R_rem1 R_rem2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun j _ => mul_nonneg (hα j).le (hβ j).le
  have hV_nn : ∀ y, 0 ≤ V_α y := fun y =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hα j).le (hv j y)
  have hU_nn : ∀ x, 0 ≤ U_β x := fun x =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hβ j).le (hu j x)
  have hrem1 : ∀ y, δ / 8 ≤ (δ - s) / 2 - V_α y ∧ (δ - s) / 2 - V_α y ≤ δ / 2 := fun y => by
    constructor <;> linarith [hV y, hs, hV_nn y, hs_nn]
  have hrem2 : ∀ x, δ / 8 ≤ (δ - s) / 2 - U_β x ∧ (δ - s) / 2 - U_β x ≤ δ / 2 := fun x => by
    constructor <;> linarith [hU x, hs, hU_nn x, hs_nn]
  refine ⟨?_, hrem1, hrem2, ?_, ?_, ?_⟩
  · ext x y
    have hxy := congrArg (fun M : Matrix (PosSet f) (NegSet f) ℝ => M x y) hdecomp
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, shiftedMat] at hxy
    simp only [Matrix.add_apply, Matrix.sum_apply, R_pert, R_rem1, R_rem2,
      Matrix.vecMulVec_apply, shiftedMat, V_α, U_β, s, δ]
    have hexp : (∑ j : Fin r, (u j x + α j) * (v j y + β j)) =
        (∑ j : Fin r, u j x * v j y) + (∑ j : Fin r, β j * u j x) +
        (∑ j : Fin r, α j * v j y) + (∑ j : Fin r, α j * β j) := by
      have hterm : ∀ j : Fin r, (u j x + α j) * (v j y + β j) =
          u j x * v j y + β j * u j x + α j * v j y + α j * β j := fun j => by ring
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [hexp, ← hxy]
    ring
  · intro j
    exact ⟨fun x => u j x + α j, fun y => v j y + β j,
      fun x => by linarith [hu j x, hα j], fun y => by linarith [hv j y, hβ j], rfl⟩
  · exact ⟨fun _ => 1, fun y => (δ - s) / 2 - V_α y,
      fun _ => zero_le_one, fun y => by linarith [(hrem1 y).1, hδ], rfl⟩
  · exact ⟨fun x => (δ - s) / 2 - U_β x, fun _ => 1,
      fun x => by linarith [(hrem2 x).1, hδ], fun _ => zero_le_one, rfl⟩

private lemma tauMass_rem_bound {n : ℕ} (f : BoolFunc n)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) (hn_ge1 : (1 : ℝ) ≤ (n : ℝ))
    (hA_pos : (0 : ℝ) < Fintype.card (PosSet f))
    (hB_pos : (0 : ℝ) < Fintype.card (NegSet f))
    (hQ1_pos : (0 : ℝ) < ((Q_k f 1).card : ℝ))
    (M : Matrix (PosSet f) (NegSet f) ℝ)
    (hM : ∀ x y, δ / 8 ≤ M x y ∧ M x y ≤ δ / 2) :
    δ ^ 2 / (25 * (n : ℝ) ^ 2) *
      (((Q_k f 1).card : ℝ) / ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ))) ≤
      tauMass f M := by
  unfold tauMass
  have hM_nn : IsNonneg M := fun x y => by linarith [(hM x y).1]
  have hmu1 : (δ / 8) * ((Q_k f 1).card : ℝ) ≤ mu_k f 1 M := by
    calc _ = ∑ _p ∈ Q_k f 1, (δ / 8) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ Q_k f 1, M p.1 p.2 := Finset.sum_le_sum fun p _ => (hM p.1 p.2).1
  have hl1_le : l1Norm M ≤ (δ / 2) * ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ)) := by
    rw [l1Norm_of_nonneg hM_nn]
    calc _ ≤ ∑ _x : PosSet f, ∑ _y : NegSet f, (δ / 2) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => (hM x y).2
      _ = (δ / 2) * ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hl1_pos : 0 < l1Norm M := by
    have hge := mu_k_le_l1Norm f 1 hM_nn
    exact lt_of_lt_of_le (by positivity) (hmu1.trans hge)
  have hquarter : (1 / 4 : ℝ) *
      (((Q_k f 1).card : ℝ) / ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ))) ≤
      mu_k f 1 M / l1Norm M := by
    have heq : (1 / 4 : ℝ) *
        (((Q_k f 1).card : ℝ) / ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ))) =
        (δ / 8) * ((Q_k f 1).card : ℝ) /
          ((δ / 2) * ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ))) := by
      field_simp [hδ_pos.ne', hA_pos.ne', hB_pos.ne']; ring
    rw [heq]
    exact div_le_div₀ (mu_k_nonneg f 1 hM_nn) hmu1 hl1_pos hl1_le
  calc δ ^ 2 / (25 * (n : ℝ) ^ 2) *
          (((Q_k f 1).card : ℝ) / ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ)))
      ≤ (1 / 4 : ℝ) *
          (((Q_k f 1).card : ℝ) / ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
    _ ≤ mu_k f 1 M / l1Norm M := hquarter

private lemma tauEdge_rem_bound {n : ℕ} (f : BoolFunc n) (hf : IsNonconstant f)
    {δ D_inf : ℝ} (hδ_pos : 0 < δ) (hD_pos : 0 < D_inf) (hD_ge_δ : δ ≤ D_inf)
    (hQ1_pos : (0 : ℝ) < ((Q_k f 1).card : ℝ))
    (M : Matrix (PosSet f) (NegSet f) ℝ)
    (hM : ∀ x y, δ / 8 ≤ M x y ∧ M x y ≤ δ / 2) :
    δ ^ 2 / (25 * D_inf ^ 2) ≤ tauEdge f M := by
  unfold tauEdge
  have hM_nn : IsNonneg M := fun x y => by linarith [(hM x y).1]
  have hmu1 : (δ / 8) * ((Q_k f 1).card : ℝ) ≤ mu_k f 1 M := by
    calc _ = ∑ _p ∈ Q_k f 1, (δ / 8) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ Q_k f 1, M p.1 p.2 := Finset.sum_le_sum fun p _ => (hM p.1 p.2).1
  have hlinf_le : linfNorm M ≤ δ / 2 :=
    linfNorm_le (by positivity) fun x y => by
      rw [abs_of_nonneg (hM_nn x y)]; exact (hM x y).2
  have hlinf_pos : 0 < linfNorm M := by
    obtain ⟨⟨x₀, y₀⟩, _⟩ := nonconstant_Q1_nonempty hf
    exact lt_of_lt_of_le (by linarith [(hM x₀ y₀).1]) (entry_le_linfNorm hM_nn x₀ y₀)
  calc δ ^ 2 / (25 * D_inf ^ 2)
      ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hD_ge_δ]
    _ = ((δ / 8) * ((Q_k f 1).card : ℝ)) / (((Q_k f 1).card : ℝ) * (δ / 2)) := by
        field_simp [hδ_pos.ne', hQ1_pos.ne']; ring
    _ ≤ mu_k f 1 M / (((Q_k f 1).card : ℝ) * linfNorm M) :=
        div_le_div₀ (mu_k_nonneg f 1 hM_nn) hmu1 (mul_pos hQ1_pos hlinf_pos)
          (mul_le_mul_of_nonneg_left hlinf_le hQ1_pos.le)

/-- Theorem 3.4(3), `ℓ_1` scaling (independent of `r`): constructs `r + 2` nonnegative rank-one
terms summing to `M^ε` whose `τ_mass` ratios all satisfy
`τ_mass(R) ≥ (δ^2 / (25 n^2)) (|Q_1| / (|A||B|)) ≥ (δ^2 / (25 n^2)) τ_mass^*(ε)`. -/
theorem theorem_3_4_part3_l1_scaling {n r : ℕ} (hn : 1 ≤ n)
    (f : BoolFunc n) (hf : IsNonconstant f)
    {ε₀ ε : ℝ} (_hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1) (hε_pos : 0 < ε) (hε_lt : ε < ε₀)
    (u : Fin r → PosSet f → ℝ) (v : Fin r → NegSet f → ℝ)
    (hu : ∀ j x, 0 ≤ u j x) (hv : ∀ j y, 0 ≤ v j y)
    (hnz : ∀ j, Matrix.vecMulVec (u j) (v j) ≠ 0)
    (hdecomp : shiftedMat f ε₀ = ∑ j : Fin r, Matrix.vecMulVec (u j) (v j)) :
    let δ := ε₀ - ε
    ∃ R : Fin (r + 2) → Matrix (PosSet f) (NegSet f) ℝ,
      (∀ t, R t ∈ RankOneBox (shiftedMat f ε)) ∧
      shiftedMat f ε = ∑ t : Fin (r + 2), R t ∧
      (∀ t, δ ^ 2 / (25 * (n : ℝ) ^ 2) *
          (((Q_k f 1).card : ℝ) / ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ)))
          ≤ tauMass f (R t)) ∧
      (∀ t, δ ^ 2 / (25 * (n : ℝ) ^ 2) * tauMassStar f ε ≤ tauMass f (R t)) ∧
      (∀ t k, 0 < mu_k f k (R t) → tauMass f (R t) ≤ tauK f k (R t)) := by
  intro δ
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt1 : δ < 1 := by dsimp [δ]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hA_pos : (0 : ℝ) < Fintype.card (PosSet f) := by
    haveI := hf.nonempty_pos; exact_mod_cast Fintype.card_pos (α := PosSet f)
  have hB_pos : (0 : ℝ) < Fintype.card (NegSet f) := by
    haveI := hf.nonempty_neg; exact_mod_cast Fintype.card_pos (α := NegSet f)
  have hQ1_pos : (0 : ℝ) < ((Q_k f 1).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (nonconstant_Q1_nonempty hf)
  let γ : ℝ := δ / (4 * (n : ℝ))
  have hγ_pos : 0 < γ := div_pos hδ_pos (by positivity)
  let Su : Fin r → ℝ := fun j => ∑ x : PosSet f, u j x
  let Sv : Fin r → ℝ := fun j => ∑ y : NegSet f, v j y
  have hSu_pos : ∀ j, 0 < Su j := by
    intro j
    have hex : ∃ x y, u j x * v j y ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hnz j (Matrix.ext hall)
    obtain ⟨x₀, y₀, hxy⟩ := hex
    have hux₀ : 0 < u j x₀ := lt_of_le_of_ne (hu j x₀) (fun h => hxy (by simp [← h]))
    exact lt_of_lt_of_le hux₀
      (Finset.single_le_sum (f := u j) (fun x _ => hu j x) (mem_univ x₀))
  have hSv_pos : ∀ j, 0 < Sv j := by
    intro j
    have hex : ∃ x y, u j x * v j y ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hnz j (Matrix.ext hall)
    obtain ⟨x₀, y₀, hxy⟩ := hex
    have hvy₀ : 0 < v j y₀ := lt_of_le_of_ne (hv j y₀) (fun h => hxy (by simp [← h]))
    exact lt_of_lt_of_le hvy₀
      (Finset.single_le_sum (f := v j) (fun y _ => hv j y) (mem_univ y₀))
  let α : Fin r → ℝ := fun j => γ * Su j / (Fintype.card (PosSet f) : ℝ)
  let β : Fin r → ℝ := fun j => γ * Sv j / (Fintype.card (NegSet f) : ℝ)
  have hα_pos : ∀ j, 0 < α j := fun j => div_pos (mul_pos hγ_pos (hSu_pos j)) hA_pos
  have hβ_pos : ∀ j, 0 < β j := fun j => div_pos (mul_pos hγ_pos (hSv_pos j)) hB_pos
  have hV : ∀ y, (∑ j : Fin r, α j * v j y) ≤ δ / 4 := by
    intro y
    have heq : (∑ j : Fin r, α j * v j y) =
        (γ / (Fintype.card (PosSet f) : ℝ)) * ∑ x : PosSet f, shiftedMat f ε₀ x y := by
      have h1 : (∑ x : PosSet f, shiftedMat f ε₀ x y) = ∑ j : Fin r, Su j * v j y := by
        simp_rw [hdecomp, Matrix.sum_apply, Matrix.vecMulVec_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [α]; ring
    rw [heq]
    have hsum_le : (∑ x : PosSet f, shiftedMat f ε₀ x y) ≤ (Fintype.card (PosSet f) : ℝ) * (n : ℝ) := by
      calc _ ≤ ∑ _x : PosSet f, (n : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            simp only [shiftedMat]
            have hd : (hammingDist x.1 y.1 : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast hammingDist_le x.1 y.1
            linarith
        _ = (Fintype.card (PosSet f) : ℝ) * (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (γ / (Fintype.card (PosSet f) : ℝ)) * ∑ x : PosSet f, shiftedMat f ε₀ x y
        ≤ (γ / (Fintype.card (PosSet f) : ℝ)) * ((Fintype.card (PosSet f) : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg hγ_pos.le hA_pos.le)
      _ = δ / 4 := by dsimp [γ]; field_simp [hA_pos.ne', hn_pos.ne']
  have hU : ∀ x, (∑ j : Fin r, β j * u j x) ≤ δ / 4 := by
    intro x
    have heq : (∑ j : Fin r, β j * u j x) =
        (γ / (Fintype.card (NegSet f) : ℝ)) * ∑ y : NegSet f, shiftedMat f ε₀ x y := by
      have h1 : (∑ y : NegSet f, shiftedMat f ε₀ x y) = ∑ j : Fin r, u j x * Sv j := by
        simp_rw [hdecomp, Matrix.sum_apply, Matrix.vecMulVec_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [β]; ring
    rw [heq]
    have hsum_le : (∑ y : NegSet f, shiftedMat f ε₀ x y) ≤ (Fintype.card (NegSet f) : ℝ) * (n : ℝ) := by
      calc _ ≤ ∑ _y : NegSet f, (n : ℝ) := by
            refine Finset.sum_le_sum fun y _ => ?_
            simp only [shiftedMat]
            have hd : (hammingDist x.1 y.1 : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast hammingDist_le x.1 y.1
            linarith
        _ = (Fintype.card (NegSet f) : ℝ) * (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (γ / (Fintype.card (NegSet f) : ℝ)) * ∑ y : NegSet f, shiftedMat f ε₀ x y
        ≤ (γ / (Fintype.card (NegSet f) : ℝ)) * ((Fintype.card (NegSet f) : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg hγ_pos.le hB_pos.le)
      _ = δ / 4 := by dsimp [γ]; field_simp [hB_pos.ne', hn_pos.ne']
  have hs : (∑ j : Fin r, α j * β j) ≤ δ / 4 := by
    have heq : (∑ j : Fin r, α j * β j) =
        (γ ^ 2 / ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ))) *
          ∑ x : PosSet f, ∑ y : NegSet f, shiftedMat f ε₀ x y := by
      have h1 : (∑ x : PosSet f, ∑ y : NegSet f, shiftedMat f ε₀ x y) =
          ∑ j : Fin r, Su j * Sv j := by
        simp_rw [hdecomp, Matrix.sum_apply, Matrix.vecMulVec_apply]
        rw [Finset.sum_comm]
        have hswap : (∑ x : PosSet f, ∑ y : NegSet f, ∑ j : Fin r, u j x * v j y) =
            ∑ j : Fin r, ∑ x : PosSet f, ∑ y : NegSet f, u j x * v j y := by
          trans (∑ x : PosSet f, ∑ j : Fin r, ∑ y : NegSet f, u j x * v j y)
          · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
          · exact Finset.sum_comm
        rw [← Finset.sum_comm, hswap]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rfl
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [α, β]; ring
    rw [heq]
    have hsum_le : (∑ x : PosSet f, ∑ y : NegSet f, shiftedMat f ε₀ x y) ≤
        (Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ) * (n : ℝ) := by
      calc _ ≤ ∑ _x : PosSet f, ∑ _y : NegSet f, (n : ℝ) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            simp only [shiftedMat]
            have hd : (hammingDist x.1 y.1 : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast hammingDist_le x.1 y.1
            linarith
        _ = (Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ) * (n : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc _ ≤ (γ ^ 2 / ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ))) *
            ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = δ ^ 2 / (16 * (n : ℝ)) := by
          dsimp [γ]; field_simp [hA_pos.ne', hB_pos.ne', hn_pos.ne']; ring
      _ ≤ δ / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hid := theorem_3_4_part3_rplus2_identity f hε₀_le hε_lt u v hu hv hdecomp
    α β hα_pos hβ_pos hV hU hs
  rcases hid with ⟨hsum_eq, hrem1_b, hrem2_b, hpert_rk1, hrem1_rk1, hrem2_rk1⟩
  let s := ∑ j : Fin r, α j * β j
  let V_α : NegSet f → ℝ := fun y => ∑ j : Fin r, α j * v j y
  let U_β : PosSet f → ℝ := fun x => ∑ j : Fin r, β j * u j x
  let R_pert : Fin r → Matrix (PosSet f) (NegSet f) ℝ :=
    fun j => Matrix.vecMulVec (fun x => u j x + α j) (fun y => v j y + β j)
  let R_rem1 : Matrix (PosSet f) (NegSet f) ℝ :=
    Matrix.vecMulVec (fun _ => 1) (fun y => (δ - s) / 2 - V_α y)
  let R_rem2 : Matrix (PosSet f) (NegSet f) ℝ :=
    Matrix.vecMulVec (fun x => (δ - s) / 2 - U_β x) (fun _ => 1)
  let R : Fin (r + 2) → Matrix (PosSet f) (NegSet f) ℝ :=
    Fin.addCases R_pert (fun i : Fin 2 => if i.1 = 0 then R_rem1 else R_rem2)
  have hR_sum : shiftedMat f ε = ∑ t : Fin (r + 2), R t := by
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    simp only [R, Fin.addCases_left, Fin.addCases_right]
    dsimp only [Fin.val_zero, Fin.val_one]
    simp only [↓reduceIte, one_ne_zero]
    rw [← add_assoc]
    exact hsum_eq
  have hR_rk1 : ∀ t, IsNonnegRankOne (R t) := by
    intro t
    refine Fin.addCases (fun j => by simpa [R] using hpert_rk1 j) (fun i : Fin 2 => ?_) t
    fin_cases i
    · simpa [R] using hrem1_rk1
    · simpa [R] using hrem2_rk1
  have hR_box : ∀ t, R t ∈ RankOneBox (shiftedMat f ε) := by
    intro t
    refine ⟨hR_rk1 t, fun x y => ?_⟩
    rw [hR_sum, Matrix.sum_apply]
    exact Finset.single_le_sum (f := fun t' => R t' x y)
      (fun t' _ => (hR_rk1 t').isNonneg x y) (mem_univ t)
  have htau_bound : ∀ t, δ ^ 2 / (25 * (n : ℝ) ^ 2) *
      (((Q_k f 1).card : ℝ) / ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ))) ≤
      tauMass f (R t) := by
    intro t
    refine Fin.addCases ?_ ?_ t
    · intro j
      simp only [R, Fin.addCases_left]
      unfold tauMass
      have hl1 : l1Norm (R_pert j) = (1 + γ) ^ 2 * (Su j * Sv j) := by
        rw [l1Norm_of_nonneg (hpert_rk1 j).isNonneg]
        simp only [Matrix.vecMulVec_apply, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hSu' : Su j + (Fintype.card (PosSet f) : ℝ) * α j = (1 + γ) * Su j := by
          dsimp only [α]; field_simp [hA_pos.ne']
        have hSv' : Sv j + (Fintype.card (NegSet f) : ℝ) * β j = (1 + γ) * Sv j := by
          dsimp only [β]; field_simp [hB_pos.ne']
        change (Su j + (Fintype.card (PosSet f) : ℝ) * α j) *
            (Sv j + (Fintype.card (NegSet f) : ℝ) * β j) = _
        rw [hSu', hSv']; ring
      have hmu1 : α j * β j * ((Q_k f 1).card : ℝ) ≤ mu_k f 1 (R_pert j) := by
        calc α j * β j * ((Q_k f 1).card : ℝ)
            = ∑ _p ∈ Q_k f 1, α j * β j := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ p ∈ Q_k f 1, R_pert j p.1 p.2 := by
              refine Finset.sum_le_sum fun p _ => ?_
              simp only [R_pert, Matrix.vecMulVec_apply]
              nlinarith [hu j p.1, hv j p.2, hα_pos j, hβ_pos j]
      have hl1_pos : 0 < l1Norm (R_pert j) := by
        rw [hl1]; exact mul_pos (by positivity) (mul_pos (hSu_pos j) (hSv_pos j))
      have hfrac_eq : α j * β j * ((Q_k f 1).card : ℝ) / l1Norm (R_pert j) =
          (δ ^ 2 / (4 * (n : ℝ) + δ) ^ 2) *
            (((Q_k f 1).card : ℝ) / ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ))) := by
        rw [hl1]
        dsimp only [α, β, γ]
        have h4n : 4 * (n : ℝ) + δ ≠ 0 := by positivity
        field_simp [hA_pos.ne', hB_pos.ne', hn_pos.ne', (hSu_pos j).ne', (hSv_pos j).ne', h4n]
      calc δ ^ 2 / (25 * (n : ℝ) ^ 2) *
              (((Q_k f 1).card : ℝ) / ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ)))
          ≤ (δ ^ 2 / (4 * (n : ℝ) + δ) ^ 2) *
              (((Q_k f 1).card : ℝ) / ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity)
            nlinarith
        _ = α j * β j * ((Q_k f 1).card : ℝ) / l1Norm (R_pert j) := hfrac_eq.symm
        _ ≤ mu_k f 1 (R_pert j) / l1Norm (R_pert j) :=
            div_le_div_of_nonneg_right hmu1 hl1_pos.le
    · intro i
      fin_cases i
      · simp only [R, Fin.addCases_right, ↓reduceIte]
        exact tauMass_rem_bound f hδ_pos hδ_lt1 hn_ge1 hA_pos hB_pos hQ1_pos R_rem1
          (fun x y => by simpa only [R_rem1, Matrix.vecMulVec_apply, one_mul] using hrem1_b y)
      · simp only [R, Fin.addCases_right, one_ne_zero, ↓reduceIte]
        exact tauMass_rem_bound f hδ_pos hδ_lt1 hn_ge1 hA_pos hB_pos hQ1_pos R_rem2
          (fun x y => by simpa only [R_rem2, Matrix.vecMulVec_apply, mul_one] using hrem2_b x)
  have hstar_le := tauMassStar_le f hf hε_pos (by linarith)
  refine ⟨R, hR_box, hR_sum, htau_bound, ?_, ?_⟩
  · intro t
    calc δ ^ 2 / (25 * (n : ℝ) ^ 2) * tauMassStar f ε
        ≤ δ ^ 2 / (25 * (n : ℝ) ^ 2) *
            (((Q_k f 1).card : ℝ) / ((Fintype.card (PosSet f) : ℝ) * (Fintype.card (NegSet f) : ℝ))) :=
          mul_le_mul_of_nonneg_left hstar_le (by positivity)
      _ ≤ tauMass f (R t) := htau_bound t
  · intro t k hmuk_pos
    unfold tauMass tauK
    exact div_le_div_of_nonneg_left (mu_k_nonneg f 1 (hR_rk1 t).isNonneg)
      hmuk_pos (mu_k_le_l1Norm f k (hR_rk1 t).isNonneg)

/-- Theorem 3.4(3), `ℓ_∞` scaling: after balancing each factor to `‖u_j‖_∞ = ‖v_j‖_∞ = ρ_j`,
constructs `r + 2` nonnegative rank-one terms summing to `M^ε` with
`τ_edge(R) ≥ δ^2 / (25 D_∞^2) ≥ δ^2 / (25 r^2 n^2)` and `τ_∞(R) ≥ (δ^2 / (25 D_∞^2)) |Q_1|`. -/
theorem theorem_3_4_part3_linf_scaling {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (f : BoolFunc n) (hf : IsNonconstant f)
    {ε₀ ε : ℝ} (_hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1) (_hε_pos : 0 < ε) (hε_lt : ε < ε₀)
    (u : Fin r → PosSet f → ℝ) (v : Fin r → NegSet f → ℝ)
    (hu : ∀ j x, 0 ≤ u j x) (hv : ∀ j y, 0 ≤ v j y)
    (hnz : ∀ j, Matrix.vecMulVec (u j) (v j) ≠ 0)
    (hdecomp : shiftedMat f ε₀ = ∑ j : Fin r, Matrix.vecMulVec (u j) (v j)) :
    let δ := ε₀ - ε
    let S_inf := ∑ j : Fin r, linfNorm (Matrix.vecMulVec (u j) (v j))
    let D_inf := max S_inf δ
    S_inf ≤ (r : ℝ) * (n : ℝ) ∧
    ∃ R : Fin (r + 2) → Matrix (PosSet f) (NegSet f) ℝ,
      (∀ t, R t ∈ RankOneBox (shiftedMat f ε)) ∧
      shiftedMat f ε = ∑ t : Fin (r + 2), R t ∧
      (∀ t, δ ^ 2 / (25 * D_inf ^ 2) ≤ tauEdge f (R t)) ∧
      (∀ t, δ ^ 2 / (25 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2) ≤ tauEdge f (R t)) ∧
      (∀ t, δ ^ 2 / (25 * D_inf ^ 2) * ((Q_k f 1).card : ℝ) ≤ tauInfty f (R t)) := by
  intro δ S_inf D_inf
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt1 : δ < 1 := by dsimp [δ]; linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hQ1_pos : (0 : ℝ) < ((Q_k f 1).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (nonconstant_Q1_nonempty hf)
  haveI : Nonempty (PosSet f) := hf.nonempty_pos
  haveI : Nonempty (NegSet f) := hf.nonempty_neg
  have hA_ne : (univ : Finset (PosSet f)).Nonempty := Finset.univ_nonempty
  have hB_ne : (univ : Finset (NegSet f)).Nonempty := Finset.univ_nonempty
  let uMax : Fin r → ℝ := fun j => univ.sup' hA_ne (u j)
  let vMax : Fin r → ℝ := fun j => univ.sup' hB_ne (v j)
  have huMax_pos : ∀ j, 0 < uMax j := by
    intro j
    have hex : ∃ x y, u j x * v j y ≠ 0 := by
      by_contra hall; push_neg at hall; exact hnz j (Matrix.ext hall)
    obtain ⟨x₀, y₀, hxy⟩ := hex
    have hux₀ : 0 < u j x₀ := lt_of_le_of_ne (hu j x₀) (fun h => hxy (by simp [← h]))
    exact lt_of_lt_of_le hux₀ (Finset.le_sup' (u j) (mem_univ x₀))
  have hvMax_pos : ∀ j, 0 < vMax j := by
    intro j
    have hex : ∃ x y, u j x * v j y ≠ 0 := by
      by_contra hall; push_neg at hall; exact hnz j (Matrix.ext hall)
    obtain ⟨x₀, y₀, hxy⟩ := hex
    have hvy₀ : 0 < v j y₀ := lt_of_le_of_ne (hv j y₀) (fun h => hxy (by simp [← h]))
    exact lt_of_lt_of_le hvy₀ (Finset.le_sup' (v j) (mem_univ y₀))
  have hlinf_eq : ∀ j, linfNorm (Matrix.vecMulVec (u j) (v j)) = uMax j * vMax j := by
    intro j
    apply le_antisymm
    · exact linfNorm_vecMulVec (u j) (v j) (hu j) (hv j)
        (fun x => Finset.le_sup' (u j) (mem_univ x))
        (fun y => Finset.le_sup' (v j) (mem_univ y))
        (huMax_pos j).le (hvMax_pos j).le
    · obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' hA_ne (u j)
      obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_sup' hB_ne (v j)
      dsimp only [uMax, vMax]
      rw [hx₀, hy₀]
      exact entry_le_linfNorm (fun x y => mul_nonneg (hu j x) (hv j y)) x₀ y₀
  have hlinf_le_n : ∀ j, linfNorm (Matrix.vecMulVec (u j) (v j)) ≤ (n : ℝ) := by
    intro j
    apply linfNorm_le (by positivity)
    intro x y
    have hnn := mul_nonneg (hu j x) (hv j y)
    rw [Matrix.vecMulVec_apply, abs_of_nonneg hnn]
    have hle : u j x * v j y ≤ shiftedMat f ε₀ x y := by
      rw [hdecomp, Matrix.sum_apply]
      exact Finset.single_le_sum (f := fun j' => Matrix.vecMulVec (u j') (v j') x y)
        (fun j' _ => mul_nonneg (hu j' x) (hv j' y)) (mem_univ j)
    have hd : (hammingDist x.1 y.1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hammingDist_le x.1 y.1
    simp only [shiftedMat] at hle
    linarith
  have hS_le : S_inf ≤ (r : ℝ) * (n : ℝ) := by
    calc S_inf ≤ ∑ _j : Fin r, (n : ℝ) := Finset.sum_le_sum fun j _ => hlinf_le_n j
      _ = (r : ℝ) * (n : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hD_pos : 0 < D_inf := lt_of_lt_of_le hδ_pos (le_max_right _ _)
  have hD_ge_S : S_inf ≤ D_inf := le_max_left _ _
  have hD_ge_δ : δ ≤ D_inf := le_max_right _ _
  have hD_le_rn : D_inf ≤ (r : ℝ) * (n : ℝ) := max_le hS_le (by nlinarith)
  -- Rescale factors to balanced `u'`, `v'` with `‖u'_j‖_∞ = ‖v'_j‖_∞ = ρ_j`.
  let ρ : Fin r → ℝ := fun j => Real.sqrt (linfNorm (Matrix.vecMulVec (u j) (v j)))
  have hρ_pos : ∀ j, 0 < ρ j := fun j => by
    rw [show ρ j = Real.sqrt (uMax j * vMax j) by simp [ρ, hlinf_eq]]
    exact Real.sqrt_pos.mpr (mul_pos (huMax_pos j) (hvMax_pos j))
  have hρ_sq : ∀ j, ρ j ^ 2 = linfNorm (Matrix.vecMulVec (u j) (v j)) := fun j =>
    Real.sq_sqrt (linfNorm_nonneg _)
  let u' : Fin r → PosSet f → ℝ := fun j x => (ρ j / uMax j) * u j x
  let v' : Fin r → NegSet f → ℝ := fun j y => (ρ j / vMax j) * v j y
  have hu' : ∀ j x, 0 ≤ u' j x := fun j x =>
    mul_nonneg (div_nonneg (hρ_pos j).le (huMax_pos j).le) (hu j x)
  have hv' : ∀ j y, 0 ≤ v' j y := fun j y =>
    mul_nonneg (div_nonneg (hρ_pos j).le (hvMax_pos j).le) (hv j y)
  have hu'_le : ∀ j x, u' j x ≤ ρ j := fun j x => by
    dsimp [u']
    calc (ρ j / uMax j) * u j x ≤ (ρ j / uMax j) * uMax j :=
          mul_le_mul_of_nonneg_left (Finset.le_sup' (u j) (mem_univ x))
            (div_nonneg (hρ_pos j).le (huMax_pos j).le)
      _ = ρ j := div_mul_cancel₀ _ (huMax_pos j).ne'
  have hv'_le : ∀ j y, v' j y ≤ ρ j := fun j y => by
    dsimp [v']
    calc (ρ j / vMax j) * v j y ≤ (ρ j / vMax j) * vMax j :=
          mul_le_mul_of_nonneg_left (Finset.le_sup' (v j) (mem_univ y))
            (div_nonneg (hρ_pos j).le (hvMax_pos j).le)
      _ = ρ j := div_mul_cancel₀ _ (hvMax_pos j).ne'
  have hdecomp' : shiftedMat f ε₀ = ∑ j : Fin r, Matrix.vecMulVec (u' j) (v' j) := by
    rw [hdecomp]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext x y
    simp only [Matrix.vecMulVec_apply, u', v']
    have hsq : ρ j ^ 2 = uMax j * vMax j := by rw [hρ_sq, hlinf_eq]
    field_simp [(huMax_pos j).ne', (hvMax_pos j).ne']
    rw [hsq]; ring
  let α : Fin r → ℝ := fun j => (δ / (4 * D_inf)) * ρ j
  have hα_pos : ∀ j, 0 < α j := fun j => mul_pos (div_pos hδ_pos (by positivity)) (hρ_pos j)
  have hV : ∀ y, (∑ j : Fin r, α j * v' j y) ≤ δ / 4 := fun y => by
    calc (∑ j : Fin r, α j * v' j y)
        ≤ ∑ j : Fin r, (δ / (4 * D_inf)) * ρ j ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          dsimp [α]; rw [sq, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hv'_le j y) (hρ_pos j).le) (by positivity)
      _ = (δ / (4 * D_inf)) * S_inf := by
          rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ => hρ_sq j
      _ ≤ (δ / (4 * D_inf)) * D_inf := mul_le_mul_of_nonneg_left hD_ge_S (by positivity)
      _ = δ / 4 := by field_simp [hD_pos.ne']
  have hU : ∀ x, (∑ j : Fin r, α j * u' j x) ≤ δ / 4 := fun x => by
    calc (∑ j : Fin r, α j * u' j x)
        ≤ ∑ j : Fin r, (δ / (4 * D_inf)) * ρ j ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          dsimp [α]; rw [sq, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hu'_le j x) (hρ_pos j).le) (by positivity)
      _ = (δ / (4 * D_inf)) * S_inf := by
          rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ => hρ_sq j
      _ ≤ (δ / (4 * D_inf)) * D_inf := mul_le_mul_of_nonneg_left hD_ge_S (by positivity)
      _ = δ / 4 := by field_simp [hD_pos.ne']
  have hs : (∑ j : Fin r, α j * α j) ≤ δ / 4 := by
    have heq : (∑ j : Fin r, α j * α j) = (δ ^ 2 / (16 * D_inf ^ 2)) * S_inf := by
      have hterm : ∀ j : Fin r, α j * α j = (δ ^ 2 / (16 * D_inf ^ 2)) * ρ j ^ 2 := fun j => by
        dsimp [α]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ => hρ_sq j
    rw [heq]
    calc (δ ^ 2 / (16 * D_inf ^ 2)) * S_inf
        ≤ (δ ^ 2 / (16 * D_inf ^ 2)) * D_inf := mul_le_mul_of_nonneg_left hD_ge_S (by positivity)
      _ = (δ / D_inf) * (δ / 16) := by field_simp [hD_pos.ne']
      _ ≤ 1 * (δ / 16) :=
          mul_le_mul_of_nonneg_right ((div_le_one hD_pos).mpr hD_ge_δ) (by positivity)
      _ ≤ δ / 4 := by linarith
  have hid := theorem_3_4_part3_rplus2_identity f hε₀_le hε_lt u' v' hu' hv' hdecomp'
    α α hα_pos hα_pos hV hU hs
  rcases hid with ⟨hsum_eq, hrem1_b, hrem2_b, hpert_rk1, hrem1_rk1, hrem2_rk1⟩
  let s := ∑ j : Fin r, α j * α j
  let V_α : NegSet f → ℝ := fun y => ∑ j : Fin r, α j * v' j y
  let U_β : PosSet f → ℝ := fun x => ∑ j : Fin r, α j * u' j x
  let R_pert : Fin r → Matrix (PosSet f) (NegSet f) ℝ :=
    fun j => Matrix.vecMulVec (fun x => u' j x + α j) (fun y => v' j y + α j)
  let R_rem1 : Matrix (PosSet f) (NegSet f) ℝ :=
    Matrix.vecMulVec (fun _ => 1) (fun y => (δ - s) / 2 - V_α y)
  let R_rem2 : Matrix (PosSet f) (NegSet f) ℝ :=
    Matrix.vecMulVec (fun x => (δ - s) / 2 - U_β x) (fun _ => 1)
  let R : Fin (r + 2) → Matrix (PosSet f) (NegSet f) ℝ :=
    Fin.addCases R_pert (fun i : Fin 2 => if i.1 = 0 then R_rem1 else R_rem2)
  have hR_sum : shiftedMat f ε = ∑ t : Fin (r + 2), R t := by
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    simp only [R, Fin.addCases_left, Fin.addCases_right]
    dsimp only [Fin.val_zero, Fin.val_one]
    simp only [↓reduceIte, one_ne_zero]
    rw [← add_assoc]
    exact hsum_eq
  have hR_rk1 : ∀ t, IsNonnegRankOne (R t) := by
    intro t
    refine Fin.addCases (fun j => by simpa [R] using hpert_rk1 j) (fun i : Fin 2 => ?_) t
    fin_cases i
    · simpa [R] using hrem1_rk1
    · simpa [R] using hrem2_rk1
  have hR_box : ∀ t, R t ∈ RankOneBox (shiftedMat f ε) := fun t =>
    ⟨hR_rk1 t, fun x y => by
      rw [hR_sum, Matrix.sum_apply]
      exact Finset.single_le_sum (f := fun t' => R t' x y)
        (fun t' _ => (hR_rk1 t').isNonneg x y) (mem_univ t)⟩
  have htauEdge : ∀ t, δ ^ 2 / (25 * D_inf ^ 2) ≤ tauEdge f (R t) := by
    intro t
    refine Fin.addCases ?_ ?_ t
    · intro j
      simp only [R, Fin.addCases_left]
      unfold tauEdge
      have hmu1 : α j ^ 2 * ((Q_k f 1).card : ℝ) ≤ mu_k f 1 (R_pert j) := by
        calc _ = ∑ _p ∈ Q_k f 1, α j * α j := by rw [Finset.sum_const, nsmul_eq_mul, sq]; ring
          _ ≤ ∑ p ∈ Q_k f 1, R_pert j p.1 p.2 := by
              refine Finset.sum_le_sum fun p _ => ?_
              simp only [R_pert, Matrix.vecMulVec_apply]
              nlinarith [hu' j p.1, hv' j p.2, hα_pos j]
      have hlinf_le : linfNorm (R_pert j) ≤ (25 / 16 : ℝ) * ρ j ^ 2 := by
        have h1 : linfNorm (R_pert j) ≤ (ρ j + α j) * (ρ j + α j) :=
          linfNorm_vecMulVec _ _
            (fun x => by linarith [hu' j x, hα_pos j])
            (fun y => by linarith [hv' j y, hα_pos j])
            (fun x => by linarith [hu'_le j x])
            (fun y => by linarith [hv'_le j y])
            (by linarith [hρ_pos j, hα_pos j]) (by linarith [hρ_pos j, hα_pos j])
        have hα_le : α j ≤ (1 / 4 : ℝ) * ρ j := by
          dsimp [α]
          have : δ / (4 * D_inf) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          exact mul_le_mul_of_nonneg_right this (hρ_pos j).le
        nlinarith [hρ_pos j, hα_pos j, hα_le, h1]
      have hlinf_pos : 0 < linfNorm (R_pert j) := by
        obtain ⟨⟨x₀, y₀⟩, _⟩ := nonconstant_Q1_nonempty hf
        have hpos_entry : 0 < R_pert j x₀ y₀ := by
          simp only [R_pert, Matrix.vecMulVec_apply]
          exact mul_pos (by linarith [hu' j x₀, hα_pos j]) (by linarith [hv' j y₀, hα_pos j])
        exact lt_of_lt_of_le hpos_entry (entry_le_linfNorm (hpert_rk1 j).isNonneg x₀ y₀)
      have heq_rhs : δ ^ 2 / (25 * D_inf ^ 2) =
          (α j ^ 2 * ((Q_k f 1).card : ℝ)) /
            (((Q_k f 1).card : ℝ) * ((25 / 16 : ℝ) * ρ j ^ 2)) := by
        dsimp [α]; field_simp [hD_pos.ne', hQ1_pos.ne', (hρ_pos j).ne']; ring
      rw [heq_rhs]
      exact div_le_div₀ (mu_k_nonneg f 1 (hpert_rk1 j).isNonneg) hmu1
        (mul_pos hQ1_pos hlinf_pos) (mul_le_mul_of_nonneg_left hlinf_le hQ1_pos.le)
    · intro i
      fin_cases i
      · simp only [R, Fin.addCases_right, ↓reduceIte]
        exact tauEdge_rem_bound f hf hδ_pos hD_pos hD_ge_δ hQ1_pos R_rem1
          (fun x y => by simpa only [R_rem1, Matrix.vecMulVec_apply, one_mul] using hrem1_b y)
      · simp only [R, Fin.addCases_right, one_ne_zero, ↓reduceIte]
        exact tauEdge_rem_bound f hf hδ_pos hD_pos hD_ge_δ hQ1_pos R_rem2
          (fun x y => by simpa only [R_rem2, Matrix.vecMulVec_apply, mul_one] using hrem2_b x)
  refine ⟨hS_le, R, hR_box, hR_sum, htauEdge, ?_, ?_⟩
  · intro t
    calc δ ^ 2 / (25 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2)
        ≤ δ ^ 2 / (25 * D_inf ^ 2) := by
          apply div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity)
          have hsq : D_inf ^ 2 ≤ ((r : ℝ) * (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hD_pos.le hD_le_rn 2
          linarith [show ((r : ℝ) * (n : ℝ)) ^ 2 = (r : ℝ) ^ 2 * (n : ℝ) ^ 2 by ring]
      _ ≤ tauEdge f (R t) := htauEdge t
  · intro t
    have h1 := mul_le_mul_of_nonneg_right (htauEdge t) hQ1_pos.le
    unfold tauEdge at h1
    unfold tauInfty
    calc δ ^ 2 / (25 * D_inf ^ 2) * ((Q_k f 1).card : ℝ)
        ≤ mu_k f 1 (R t) / (((Q_k f 1).card : ℝ) * linfNorm (R t)) * ((Q_k f 1).card : ℝ) := h1
      _ = mu_k f 1 (R t) / linfNorm (R t) := by
          rw [mul_comm ((Q_k f 1).card : ℝ) (linfNorm (R t)), ← div_div,
            div_mul_cancel₀ _ hQ1_pos.ne']

/-! ## Proposition 3.6: Fixed-`ε = 1` Witness and Fooling-Set Caps -/

/-- Pair-disagreement rank-one indicator `R_{i,j;a,b}` for `M^1 = M(f) - J`. -/
def R_pair {n : ℕ} (f : BoolFunc n) (i j : Fin n) (a b : Bool) :
    Matrix (PosSet f) (NegSet f) ℝ :=
  Matrix.vecMulVec
    (fun x => if x.1 i = a ∧ x.1 j = b then 1 else 0)
    (fun y => if y.1 i = !a ∧ y.1 j = !b then 1 else 0)

lemma R_pair_isNonnegRankOne {n : ℕ} (f : BoolFunc n) (i j : Fin n) (a b : Bool) :
    IsNonnegRankOne (R_pair f i j a b) :=
  ⟨fun x => if x.1 i = a ∧ x.1 j = b then 1 else 0,
   fun y => if y.1 i = !a ∧ y.1 j = !b then 1 else 0,
   fun _ => by dsimp only; split_ifs <;> norm_num,
   fun _ => by dsimp only; split_ifs <;> norm_num,
   rfl⟩

lemma card_lt_pairs (n : ℕ) :
    2 * ((univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card = n * (n - 1) := by
  let Slt := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
  let Sgt := (univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1
  let Seq := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2
  have hgt_eq : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp; simp only [Sgt, Slt, mem_filter, mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro p hp; refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Sgt, Slt, mem_filter, mem_univ, true_and] at hp ⊢; exact hp
  have heq_card : Seq.card = n := by
    refine (Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_).trans (by rw [Finset.card_univ, Fintype.card_fin])
    · intro p _; exact mem_univ p.1
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Seq, mem_filter, mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
    · intro i _; exact ⟨(i, i), by simp [Seq], rfl⟩
  have hunion : Slt ∪ Sgt ∪ Seq = univ := by
    ext ⟨i, j⟩
    simp only [Slt, Sgt, Seq, mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hd1 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
  have hd2 : Disjoint (Slt ∪ Sgt) Seq := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Slt, Sgt, Seq, mem_union, mem_filter, mem_univ, true_and] at hp1 hp2
    rcases hp1 with h | h <;> exact ne_of_lt h (by first | exact hp2 | exact hp2.symm)
  have htot : Slt.card + Sgt.card + Seq.card = n * n := by
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hnn : n * n = n * (n - 1) + n := by
    cases n with
    | zero => simp
    | succ m => simp [Nat.mul_succ, Nat.succ_mul]
  change 2 * Slt.card = n * (n - 1)
  omega

/-- Proposition 3.6(1): every witness `W^1` nonnegative on `Q_{≥ 2}` obeys `RR(W^1; M^1) ≤ 2n(n-1)`. -/
theorem proposition_3_6_part1_eps1_witness {n : ℕ} (_hn : 2 ≤ n) (f : BoolFunc n)
    (W : Matrix (PosSet f) (NegSet f) ℝ)
    (hW : ∀ x y, 2 ≤ hammingDist x.1 y.1 → 0 ≤ W x y)
    (hα : 0 < alphaBox W (shiftedMat f 1)) :
    rrRatio W (shiftedMat f 1) ≤ 2 * (n : ℝ) * ((n : ℝ) - 1) := by
  let P := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
  have hbox : ∀ p ∈ P, ∀ a b : Bool, R_pair f p.1 p.2 a b ∈ RankOneBox (shiftedMat f 1) := by
    intro p hp a b
    simp only [P, mem_filter, mem_univ, true_and] at hp
    refine ⟨R_pair_isNonnegRankOne f p.1 p.2 a b, fun x y => ?_⟩
    simp only [R_pair, Matrix.vecMulVec_apply, shiftedMat]
    by_cases hcond : (x.1 p.1 = a ∧ x.1 p.2 = b) ∧ (y.1 p.1 = !a ∧ y.1 p.2 = !b)
    · rw [if_pos hcond.1, if_pos hcond.2, mul_one]
      have hne1 : x.1 p.1 ≠ y.1 p.1 := by rw [hcond.1.1, hcond.2.1]; cases a <;> decide
      have hne2 : x.1 p.2 ≠ y.1 p.2 := by rw [hcond.1.2, hcond.2.2]; cases b <;> decide
      have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ univ.filter (fun i => x.1 i ≠ y.1 i) := by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [hne1, hne2]
      have hcard2 : 2 ≤ hammingDist x.1 y.1 := by
        unfold hammingDist
        calc 2 = ({p.1, p.2} : Finset (Fin n)).card := (Finset.card_pair (ne_of_lt hp)).symm
          _ ≤ _ := Finset.card_le_card hsub
      have h2r : (2 : ℝ) ≤ (hammingDist x.1 y.1 : ℝ) := by exact_mod_cast hcard2
      linarith
    · have hzero : (if x.1 p.1 = a ∧ x.1 p.2 = b then (1 : ℝ) else 0) *
          (if y.1 p.1 = !a ∧ y.1 p.2 = !b then (1 : ℝ) else 0) = 0 := by
        by_cases h1 : x.1 p.1 = a ∧ x.1 p.2 = b
        · have h2 : ¬ (y.1 p.1 = !a ∧ y.1 p.2 = !b) := fun h => hcond ⟨h1, h⟩
          simp [h1, h2]
        · simp [h1]
      rw [hzero]
      exact shiftedMat_nonneg_of_le_one f le_rfl x y
  have hsum_ge : ∀ x y, shiftedMat f 1 x y ≤
      (∑ p ∈ P, ∑ a : Bool, ∑ b : Bool, R_pair f p.1 p.2 a b) x y := by
    intro x y
    let D := univ.filter fun i : Fin n => x.1 i ≠ y.1 i
    have hD_card : D.card = hammingDist x.1 y.1 := rfl
    have heq : (∑ p ∈ P, ∑ a : Bool, ∑ b : Bool, R_pair f p.1 p.2 a b) x y =
        (((P.filter fun p => p.1 ∈ D ∧ p.2 ∈ D).card : ℕ) : ℝ) := by
      simp only [Matrix.sum_apply, R_pair, Matrix.vecMulVec_apply]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Fintype.sum_bool, D, mem_filter, mem_univ, true_and]
      cases hx1 : x.1 p.1 <;> cases hx2 : x.1 p.2 <;>
        cases hy1 : y.1 p.1 <;> cases hy2 : y.1 p.2 <;> simp
    rw [heq]
    have h2card : 2 * (P.filter fun p => p.1 ∈ D ∧ p.2 ∈ D).card = D.card * (D.card - 1) := by
      let Dlt := (D ×ˢ D).filter fun p => p.1 < p.2
      let Dgt := (D ×ˢ D).filter fun p => p.2 < p.1
      let Deq := (D ×ˢ D).filter fun p => p.1 = p.2
      have hPf : (P.filter fun p => p.1 ∈ D ∧ p.2 ∈ D) = Dlt := by
        ext p; simp only [P, Dlt, mem_filter, mem_univ, true_and, mem_product]; tauto
      rw [hPf]
      have hgt : Dgt.card = Dlt.card := by
        refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
        · intro p hp; simp only [Dgt, Dlt, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
        · intro p hp; refine ⟨p.swap, ?_, Prod.swap_swap p⟩
          simp only [Dgt, Dlt, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      have heqD : Deq.card = D.card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; simp only [Deq, mem_filter, mem_product] at hp; exact hp.1.1
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Deq, mem_filter, mem_product] at hp₁ hp₂
          exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
        · intro i hi; exact ⟨(i, i), by simp [Deq, hi], rfl⟩
      have hun : Dlt ∪ Dgt ∪ Deq = D ×ˢ D := by
        ext ⟨i, j⟩
        simp only [Dlt, Dgt, Deq, mem_union, mem_filter, mem_product]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_trichotomy i j with hlt | heq | hgt'
          · exact Or.inl (Or.inl ⟨h, hlt⟩)
          · exact Or.inr ⟨h, heq⟩
          · exact Or.inl (Or.inr ⟨h, hgt'⟩)
      have hd1 : Disjoint Dlt Dgt := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
      have hd2 : Disjoint (Dlt ∪ Dgt) Deq := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Dlt, Dgt, Deq, mem_union, mem_filter, mem_product] at hp1 hp2
        rcases hp1 with h | h <;> exact ne_of_lt h.2 (by first | exact hp2.2 | exact hp2.2.symm)
      have htot : Dlt.card + Dgt.card + Deq.card = D.card * D.card := by
        rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hun,
          Finset.card_product]
      have hdd : D.card * D.card = D.card * (D.card - 1) + D.card := by
        cases hc : D.card with
        | zero => simp
        | succ m => simp [Nat.mul_succ, Nat.succ_mul]
      omega
    have hd_pos : 1 ≤ D.card := by rw [hD_card]; exact hammingDist_pos_of_pos_neg x y
    have hnat_ineq : D.card - 1 ≤ (P.filter fun p => p.1 ∈ D ∧ p.2 ∈ D).card := by
      have h2 : 2 * (D.card - 1) ≤ D.card * (D.card - 1) := by
        rcases (show D.card = 1 ∨ 2 ≤ D.card by omega) with h1 | h2
        · simp [h1]
        · exact Nat.mul_le_mul_right _ h2
      omega
    have hreal : ((D.card - 1 : ℕ) : ℝ) ≤ (((P.filter fun p => p.1 ∈ D ∧ p.2 ∈ D).card : ℕ) : ℝ) := by
      exact_mod_cast hnat_ineq
    rw [Nat.cast_sub hd_pos, Nat.cast_one, hD_card] at hreal
    simpa [shiftedMat] using hreal
  unfold rrRatio
  rw [div_le_iff₀ hα]
  have hinner_le : matInner W (shiftedMat f 1) ≤
      matInner W (∑ p ∈ P, ∑ a : Bool, ∑ b : Bool, R_pair f p.1 p.2 a b) := by
    unfold matInner
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have hd_pos : 1 ≤ hammingDist x.1 y.1 := hammingDist_pos_of_pos_neg x y
    by_cases hd1 : hammingDist x.1 y.1 = 1
    · have hlhs : shiftedMat f 1 x y = 0 := by simp [shiftedMat, hd1]
      have hrhs : (∑ p ∈ P, ∑ a : Bool, ∑ b : Bool, R_pair f p.1 p.2 a b) x y = 0 := by
        apply le_antisymm _ (by
          rw [Matrix.sum_apply]
          exact Finset.sum_nonneg fun p _ => by
            rw [Matrix.sum_apply]; exact Finset.sum_nonneg fun a _ => by
              rw [Matrix.sum_apply]; exact Finset.sum_nonneg fun b _ =>
                (R_pair_isNonnegRankOne f p.1 p.2 a b).isNonneg x y)
        calc _ ≤ ∑ p ∈ P, ∑ a : Bool, ∑ b : Bool, shiftedMat f 1 x y := by
              simp only [Matrix.sum_apply]
              exact Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun a _ =>
                Finset.sum_le_sum fun b _ => (hbox p hp a b).2 x y
          _ = 0 := by simp [hlhs]
      rw [hlhs, hrhs]
    · have hge2 : 2 ≤ hammingDist x.1 y.1 := by omega
      exact mul_le_mul_of_nonneg_left (hsum_ge x y) (hW x y hge2)
  have hsum_alpha : matInner W (∑ p ∈ P, ∑ a : Bool, ∑ b : Bool, R_pair f p.1 p.2 a b) ≤
      2 * (n : ℝ) * ((n : ℝ) - 1) * alphaBox W (shiftedMat f 1) := by
    rw [matInner_sum_right]
    calc ∑ p ∈ P, matInner W (∑ a : Bool, ∑ b : Bool, R_pair f p.1 p.2 a b)
        = ∑ p ∈ P, ∑ a : Bool, ∑ b : Bool, matInner W (R_pair f p.1 p.2 a b) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [matInner_sum_right]
          exact Finset.sum_congr rfl fun a _ => matInner_sum_right _ _ _
      _ ≤ ∑ _p ∈ P, ∑ _a : Bool, ∑ _b : Bool, alphaBox W (shiftedMat f 1) := by
          refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun b _ => matInner_le_alphaBox (hbox p hp a b) W
      _ = (4 * (P.card : ℝ)) * alphaBox W (shiftedMat f 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ = 2 * (n : ℝ) * ((n : ℝ) - 1) * alphaBox W (shiftedMat f 1) := by
          congr 1
          have h2P : 2 * P.card = n * (n - 1) := card_lt_pairs n
          have h2Pr : 2 * (P.card : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2P
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h2Pr
          linarith
  exact hinner_le.trans hsum_alpha

/-- Proposition 3.6(2): every fooling set on `M(f) - J` has size `K ≤ 2n + 1`. -/
theorem proposition_3_6_part2_fooling_set {n K : ℕ} (f : BoolFunc n)
    (x : Fin K → PosSet f) (y : Fin K → NegSet f)
    (hdiag : ∀ i : Fin K, 2 ≤ hammingDist (x i).1 (y i).1)
    (hoff : ∀ i j : Fin K, i ≠ j →
      hammingDist (x i).1 (y j).1 = 1 ∨ hammingDist (x j).1 (y i).1 = 1) :
    Function.Injective x ∧ Function.Injective y ∧ K ≤ 2 * n + 1 := by
  have hx_inj : Function.Injective x := by
    intro i j hij
    by_contra hne
    rcases hoff i j hne with h | h
    · rw [hij] at h; have := hdiag j; omega
    · rw [← hij] at h; have := hdiag i; omega
  have hy_inj : Function.Injective y := by
    intro i j hij
    by_contra hne
    rcases hoff i j hne with h | h
    · rw [← hij] at h; have := hdiag i; omega
    · rw [hij] at h; have := hdiag j; omega
  let S : Finset (Fin K × Fin K) :=
    univ.filter fun p => p.1 ≠ p.2 ∧ hammingDist (x p.1).1 (y p.2).1 = 1
  -- Lower bound `K * (K - 1) ≤ 2 * S.card`.
  have hlower : K * (K - 1) ≤ 2 * S.card := by
    let Off := (univ : Finset (Fin K × Fin K)).filter fun p => p.1 ≠ p.2
    have hOff_card : Off.card = K * (K - 1) := by
      have hlt := card_lt_pairs K
      let Slt := (univ : Finset (Fin K × Fin K)).filter fun p => p.1 < p.2
      let Sgt := (univ : Finset (Fin K × Fin K)).filter fun p => p.2 < p.1
      have hgt : Sgt.card = Slt.card := by
        refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
        · intro p hp; simp only [Sgt, Slt, mem_filter, mem_univ, true_and] at hp ⊢; exact hp
        · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
        · intro p hp; refine ⟨p.swap, ?_, Prod.swap_swap p⟩
          simp only [Sgt, Slt, mem_filter, mem_univ, true_and] at hp ⊢; exact hp
      have hun : Slt ∪ Sgt = Off := by
        ext ⟨i, j⟩
        simp only [Slt, Sgt, Off, mem_union, mem_filter, mem_univ, true_and, ne_iff_lt_or_gt]
      have hd : Disjoint Slt Sgt := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
      rw [← hun, Finset.card_union_of_disjoint hd, hgt]
      change Slt.card + Slt.card = K * (K - 1)
      have hlt' : 2 * Slt.card = K * (K - 1) := hlt
      omega
    have hsub : Off ⊆ S ∪ S.image Prod.swap := by
      intro p hp
      simp only [Off, mem_filter, mem_univ, true_and] at hp
      simp only [mem_union, mem_image, Prod.exists]
      rcases hoff p.1 p.2 hp with h | h
      · exact Or.inl (by simp [S, hp, h])
      · exact Or.inr ⟨p.2, p.1, by simp [S, hp.symm, h], rfl⟩
    calc K * (K - 1) = Off.card := hOff_card.symm
      _ ≤ (S ∪ S.image Prod.swap).card := Finset.card_le_card hsub
      _ ≤ S.card + (S.image Prod.swap).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * S.card := by omega
  -- Upper bound `S.card ≤ K * n` (each `x_i` has at most `n` Hamming-1 neighbors).
  have hupper : S.card ≤ K * n := by
    have hcard_sum : S.card =
        ∑ i : Fin K, (univ.filter fun j : Fin K => i ≠ j ∧ hammingDist (x i).1 (y j).1 = 1).card := by
      simp only [S, Finset.card_filter, Fintype.sum_prod_type]
    rw [hcard_sum]
    calc _ ≤ ∑ _i : Fin K, n := by
          refine Finset.sum_le_sum fun i _ => ?_
          let Fi := univ.filter fun j : Fin K => i ≠ j ∧ hammingDist (x i).1 (y j).1 = 1
          have hchoose : ∀ j ∈ Fi, ∃ c : Fin n, (univ.filter fun idx : Fin n => (x i).1 idx ≠ (y j).1 idx) = {c} := by
            intro j hj
            simp only [Fi, mem_filter, mem_univ, true_and] at hj
            exact Finset.card_eq_one.mp hj.2
          classical
          by_cases hn0 : n = 0
          · subst hn0
            have hemp : Fi = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro j hj
              simp only [Fi, mem_filter, mem_univ, true_and] at hj
              have := hammingDist_le (x i).1 (y j).1
              omega
            change Fi.card ≤ 0
            rw [hemp]
            simp
          · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
            let coord' : Fin K → Fin n := fun j =>
              if h : j ∈ Fi then Classical.choose (hchoose j h) else ⟨0, hn_pos⟩
            have hinj_on : Set.InjOn coord' (Fi : Set (Fin K)) := by
              intro j₁ hj₁ j₂ hj₂ hceq
              have h1 : j₁ ∈ Fi := hj₁
              have h2 : j₂ ∈ Fi := hj₂
              simp only [coord', dif_pos h1, dif_pos h2] at hceq
              have hs1 := Classical.choose_spec (hchoose j₁ h1)
              have hs2 := Classical.choose_spec (hchoose j₂ h2)
              rw [hceq] at hs1
              have hy_eq : (y j₁).1 = (y j₂).1 := by
                funext idx
                have hm1 : (x i).1 idx ≠ (y j₁).1 idx ↔ idx = Classical.choose (hchoose j₂ h2) := by
                  have := Finset.ext_iff.mp hs1 idx
                  simpa using this
                have hm2 : (x i).1 idx ≠ (y j₂).1 idx ↔ idx = Classical.choose (hchoose j₂ h2) := by
                  have := Finset.ext_iff.mp hs2 idx
                  simpa using this
                have hiff : ((x i).1 idx ≠ (y j₁).1 idx) ↔ ((x i).1 idx ≠ (y j₂).1 idx) :=
                  hm1.trans hm2.symm
                cases hx_val : (x i).1 idx <;> cases hy1 : (y j₁).1 idx <;>
                  cases hy2 : (y j₂).1 idx <;> simp [hx_val, hy1, hy2] at hiff ⊢
              exact hy_inj (Subtype.ext hy_eq)
            calc Fi.card = (Fi.image coord').card := (Finset.card_image_of_injOn hinj_on).symm
              _ ≤ (univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
              _ = n := by simp
      _ = K * n := by simp
  have hK : K ≤ 2 * n + 1 := by
    by_cases hK0 : K = 0
    · omega
    · have hmul : K * (K - 1) ≤ K * (2 * n) := by
        calc K * (K - 1) ≤ 2 * S.card := hlower
          _ ≤ 2 * (K * n) := Nat.mul_le_mul_left 2 hupper
          _ = K * (2 * n) := by ring
      have hle := Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero hK0)
      omega
  exact ⟨hx_inj, hy_inj, hK⟩

end BarrierNotes
