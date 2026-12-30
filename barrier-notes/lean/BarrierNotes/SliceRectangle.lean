import BarrierNotes.ShiftedMatrix

/-!
# Theorem 3.7: Slice-Rectangle Cap on Symmetric Stratum Witnesses for All `ε ∈ (0, 1]`

This module formalizes Theorem 3.7 of
*Dual-Witness and Iterated-Flattening Barriers for Shifted Nonnegative Rank and Tensor Border Rank*:
- Slice rectangles `sliceRect f s z m` (`U_{z,m}^{(s)}`), triangle-inequality support lower bound
  `d_H(x, y) ≥ s` (`sliceRect_support_dist_ge`), `Q_1`-freeness (`sliceRect_Q1_free`), and box
  membership (`sliceRect_scaled_mem_box`);
- Exact uniform-`z` coverage probability `p_s(k) = 1[k ≥ s, k ≡ s (mod 2)] · 2^{-k} C(k, (k+s)/2)`
  (`sliceRect_avg_z`);
- Exact consecutive ratio recurrence and sharp ratio bounds:
  `p2_ratio_le_one`, `p3_ratio_le_21_over_16`, and `ps_ratio_le_k_over_s` for `s ∈ {2, 3}`;
- Averaging identity (Eq. (3.4)), direct all-`ε` cap (`theorem_3_7_direct_cap`: `4(n-1)` at `s=2`
  and `8(n-2)` at `s=3`), and peeled cap (`theorem_3_7_peeled_cap`: `8(n-1)β` at `s=2` and
  `(256/11)(n-2)β` at `s=3`).
-/

open scoped BigOperators
open Finset

namespace BarrierNotes

/-! ## Slice Rectangles and Triangle-Inequality Support Bound -/

/-- Slice rectangle `U_{z,m}^{(s)} = 1_{d_H(x,z)=m} 1_{d_H(y,z)=m+s}^T`. -/
def sliceRect {n : ℕ} (f : BoolFunc n) (s : ℕ) (z : BoolVec n) (m : ℕ) :
    Matrix (PosSet f) (NegSet f) ℝ :=
  Matrix.vecMulVec
    (fun x => if hammingDist x.1 z = m then 1 else 0)
    (fun y => if hammingDist y.1 z = m + s then 1 else 0)

lemma sliceRect_isNonnegRankOne {n : ℕ} (f : BoolFunc n) (s : ℕ) (z : BoolVec n) (m : ℕ) :
    IsNonnegRankOne (sliceRect f s z m) :=
  ⟨fun x => if hammingDist x.1 z = m then 1 else 0,
   fun y => if hammingDist y.1 z = m + s then 1 else 0,
   fun _ => by dsimp only; split_ifs <;> norm_num,
   fun _ => by dsimp only; split_ifs <;> norm_num,
   rfl⟩

lemma sliceRect_apply {n : ℕ} (f : BoolFunc n) (s : ℕ) (z : BoolVec n) (m : ℕ)
    (x : PosSet f) (y : NegSet f) :
    sliceRect f s z m x y =
      if hammingDist x.1 z = m ∧ hammingDist y.1 z = m + s then 1 else 0 := by
  simp only [sliceRect, Matrix.vecMulVec_apply]
  split_ifs <;> simp_all

/-- Triangle inequality: every `(x, y)` in the support of `U_{z,m}^{(s)}` satisfies `d_H(x, y) ≥ s`. -/
lemma sliceRect_support_dist_ge {n : ℕ} (f : BoolFunc n) (s : ℕ) (z : BoolVec n) (m : ℕ)
    {x : PosSet f} {y : NegSet f} (h : sliceRect f s z m x y ≠ 0) :
    s ≤ hammingDist x.1 y.1 := by
  rw [sliceRect_apply] at h
  have hcond : hammingDist x.1 z = m ∧ hammingDist y.1 z = m + s := by
    by_contra hnot; exact h (if_neg hnot)
  have htri := hammingDist_triangle y.1 x.1 z
  rw [hammingDist_comm y.1 x.1, hcond.1, hcond.2] at htri
  omega

lemma sliceRect_Q1_free {n : ℕ} (f : BoolFunc n) {s : ℕ} (hs : 2 ≤ s)
    (z : BoolVec n) (m : ℕ) :
    mu_k f 1 (sliceRect f s z m) = 0 := by
  unfold mu_k
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [Q_k, mem_filter, mem_univ, true_and] at hp
  by_contra hne
  have hge := sliceRect_support_dist_ge f s z m hne
  omega

lemma sliceRect_scaled_mem_box {n : ℕ} (f : BoolFunc n) {s : ℕ} (hs : 2 ≤ s)
    {ε : ℝ} (hε : ε ≤ 1) (z : BoolVec n) (m : ℕ) :
    ((s : ℝ) - ε) • sliceRect f s z m ∈ RankOneBox (shiftedMat f ε) := by
  have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hse_nn : 0 ≤ (s : ℝ) - ε := by linarith
  refine ⟨(sliceRect_isNonnegRankOne f s z m).smul hse_nn, fun x y => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, shiftedMat]
  by_cases h0 : sliceRect f s z m x y = 0
  · rw [h0, mul_zero]
    exact shiftedMat_nonneg_of_le_one f hε x y
  · have hge := sliceRect_support_dist_ge f s z m h0
    have h1 : sliceRect f s z m x y = 1 := by
      rw [sliceRect_apply] at h0 ⊢
      split_ifs at h0 ⊢
      · rfl
      · exact absurd rfl h0
    rw [h1, mul_one]
    have hge_r : (s : ℝ) ≤ (hammingDist x.1 y.1 : ℝ) := by exact_mod_cast hge
    linarith

/-! ## Exact Uniform-`z` Coverage Probability `p_s(k)` -/

/-- Uniform-`z` coverage probability `p_s(k) = 1[k ≥ s, k ≡ s (mod 2)] · 2^{-k} C(k, (k+s)/2)`. -/
noncomputable def p_s (s k : ℕ) : ℝ :=
  if s ≤ k ∧ k % 2 = s % 2 then (Nat.choose k ((k + s) / 2) : ℝ) / (2 : ℝ) ^ k else 0

lemma p_s_self (s : ℕ) : p_s s s = 1 / (2 : ℝ) ^ s := by
  unfold p_s
  rw [if_pos ⟨le_rfl, rfl⟩]
  have hdiv : (s + s) / 2 = s := by omega
  rw [hdiv, Nat.choose_self, Nat.cast_one]

lemma p_s_nonneg (s k : ℕ) : 0 ≤ p_s s k := by
  unfold p_s
  split_ifs
  · positivity
  · exact le_rfl

lemma sliceRect_sum_m {n s : ℕ} (_hs : s ≤ n) (f : BoolFunc n) (z : BoolVec n)
    (x : PosSet f) (y : NegSet f) :
    (∑ m ∈ Finset.range (n - s + 1), sliceRect f s z m x y) =
      if hammingDist x.1 z + s = hammingDist y.1 z then 1 else 0 := by
  simp_rw [sliceRect_apply]
  by_cases h : hammingDist x.1 z + s = hammingDist y.1 z
  · rw [if_pos h]
    have hmem : hammingDist x.1 z ∈ Finset.range (n - s + 1) := by
      rw [Finset.mem_range]
      have hy : hammingDist y.1 z ≤ n := hammingDist_le y.1 z
      omega
    rw [Finset.sum_eq_single (hammingDist x.1 z)]
    · rw [if_pos ⟨rfl, h.symm⟩]
    · intro m _ hm
      rw [if_neg (fun h' => hm h'.1.symm)]
    · intro hnot; exact absurd hmem hnot
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]
    intro h'
    exact h (by rw [h'.1, h'.2])

/-- Exact uniform-`z` averaging formula for `∑_{m=0}^{n-s} U_{z,m}^{(s)}(x, y)`. -/
theorem sliceRect_avg_z {n s : ℕ} (hs : s ≤ n) (f : BoolFunc n)
    (x : PosSet f) (y : NegSet f) :
    (∑ z : BoolVec n, ∑ m ∈ Finset.range (n - s + 1), sliceRect f s z m x y) / (2 : ℝ) ^ n =
      p_s s (hammingDist x.1 y.1) := by
  simp_rw [sliceRect_sum_m hs]
  let D : Finset (Fin n) := univ.filter fun i => x.1 i ≠ y.1 i
  let E : Finset (Fin n) := Dᶜ
  let k : ℕ := hammingDist x.1 y.1
  have hDk : D.card = k := rfl
  have hk_le : k ≤ n := hammingDist_le x.1 y.1
  have hEc : E.card = n - k := by
    rw [show E = Dᶜ from rfl, Finset.card_compl, Fintype.card_fin, hDk]
  have hdiff_iff : ∀ z : BoolVec n,
      (hammingDist x.1 z + s = hammingDist y.1 z) ↔
        2 * (D.filter fun i => z i ≠ x.1 i).card + s = k := by
    intro z
    let a := (E.filter fun i => z i ≠ x.1 i).card
    let b := (D.filter fun i => z i ≠ x.1 i).card
    have hxz : hammingDist x.1 z = a + b := by
      unfold hammingDist
      have hsplit : (univ.filter fun i : Fin n => x.1 i ≠ z i) =
          (E.filter fun i => z i ≠ x.1 i) ∪ (D.filter fun i => z i ≠ x.1 i) := by
        ext i
        simp only [E, D, mem_filter, mem_univ, true_and, mem_union, mem_compl]
        by_cases hxy : x.1 i = y.1 i <;> simp [hxy, ne_comm]
      have hdisj : Disjoint (E.filter fun i => z i ≠ x.1 i) (D.filter fun i => z i ≠ x.1 i) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [E, mem_filter, mem_compl] at hi1 hi2
        exact hi1.1 hi2.1
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hyz : hammingDist y.1 z = a + (k - b) := by
      unfold hammingDist
      have hsplit : (univ.filter fun i : Fin n => y.1 i ≠ z i) =
          (E.filter fun i => z i ≠ x.1 i) ∪ (D.filter fun i => ¬ (z i ≠ x.1 i)) := by
        ext i
        simp only [E, D, mem_filter, mem_univ, true_and, mem_union, mem_compl]
        cases hxi : x.1 i <;> cases hyi : y.1 i <;> cases hzi : z i <;> simp
      have hdisj : Disjoint (E.filter fun i => z i ≠ x.1 i) (D.filter fun i => ¬ (z i ≠ x.1 i)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [E, mem_filter, mem_compl] at hi1 hi2
        exact hi1.1 hi2.1
      have hcomplD : (D.filter fun i => ¬ (z i ≠ x.1 i)).card = k - b := by
        have hsum := Finset.card_filter_add_card_filter_not (s := D) (p := fun i => z i ≠ x.1 i)
        rw [hDk] at hsum
        omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hcomplD]
    have hb_le : b ≤ k := by rw [← hDk]; exact Finset.card_filter_le _ _
    rw [hxz, hyz]
    omega
  have hsum_card : (∑ z : BoolVec n, if hammingDist x.1 z + s = hammingDist y.1 z then (1 : ℝ) else 0) =
      (((univ.filter fun z : BoolVec n => 2 * (D.filter fun i => z i ≠ x.1 i).card + s = k).card : ℕ) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : hammingDist x.1 z + s = hammingDist y.1 z
    · rw [if_pos h, if_pos ((hdiff_iff z).mp h), Nat.cast_one]
    · rw [if_neg h, if_neg (fun h' => h ((hdiff_iff z).mpr h')), Nat.cast_zero]
  rw [hsum_card]
  unfold p_s
  by_cases hpar : s ≤ k ∧ k % 2 = s % 2
  · rw [if_pos hpar]
    set r : ℕ := (k - s) / 2
    have hr_eq : 2 * r + s = k := by omega
    have hr_le : r ≤ k := by omega
    have hkr : k - r = (k + s) / 2 := by omega
    have hfilter_eq : (univ.filter fun z : BoolVec n => 2 * (D.filter fun i => z i ≠ x.1 i).card + s = k) =
        (univ.filter fun z : BoolVec n => (D.filter fun i => z i ≠ x.1 i).card = r) := by
      ext z; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hfilter_eq]
    -- Bijection with `D.powersetCard r × ({i : Fin n // i ∈ E} → Bool)`.
    let Zset := univ.filter fun z : BoolVec n => (D.filter fun i => z i ≠ x.1 i).card = r
    let Tset := (D.powersetCard r) ×ˢ (univ : Finset ({i : Fin n // i ∈ E} → Bool))
    have hcard_bij : Zset.card = Tset.card := by
      refine Finset.card_bij
        (fun z _ => (D.filter fun i => z i ≠ x.1 i, fun i : {i : Fin n // i ∈ E} => z i.1))
        ?_ ?_ ?_
      · intro z hz
        simp only [Zset, mem_filter, mem_univ, true_and] at hz
        simp only [Tset, mem_product, mem_powersetCard, mem_univ, and_true]
        exact ⟨Finset.filter_subset _ D, hz⟩
      · intro z₁ _ z₂ _ heq
        have h1 : (D.filter fun i => z₁ i ≠ x.1 i) = (D.filter fun i => z₂ i ≠ x.1 i) :=
          congrArg Prod.fst heq
        have h2 : (fun i : {i : Fin n // i ∈ E} => z₁ i.1) =
            (fun i : {i : Fin n // i ∈ E} => z₂ i.1) := congrArg Prod.snd heq
        funext i
        by_cases hi : i ∈ E
        · exact congrFun h2 ⟨i, hi⟩
        · have hiD : i ∈ D := by simp only [E, mem_compl, not_not] at hi; exact hi
          have hmem := Finset.ext_iff.mp h1 i
          simp only [mem_filter, hiD, true_and] at hmem
          cases hx_v : x.1 i <;> cases hz1 : z₁ i <;> cases hz2 : z₂ i <;> simp_all
      · rintro ⟨S, g⟩ hSg
        simp only [Tset, mem_product, mem_powersetCard, mem_univ, and_true] at hSg
        let z : BoolVec n := fun i =>
          if h : i ∈ E then g ⟨i, h⟩ else if i ∈ S then !(x.1 i) else x.1 i
        refine ⟨z, ?_, ?_⟩
        · have hfilt : (D.filter fun i => z i ≠ x.1 i) = S := by
            ext i
            simp only [mem_filter, z]
            by_cases hiS : i ∈ S
            · have hiD : i ∈ D := hSg.1 hiS
              have hiE : i ∉ E := by simp [E, hiD]
              simp only [hiD, hiS, dif_neg hiE, ↓reduceIte, true_and, iff_true]
              cases x.1 i <;> decide
            · by_cases hiD : i ∈ D
              · have hiE : i ∉ E := by simp [E, hiD]
                simp [hiD, hiS, hiE]
              · simp [hiD, hiS]
          simp only [Zset, mem_filter, mem_univ, true_and, hfilt, hSg.2]
        · apply Prod.ext
          · ext i
            simp only [mem_filter, z]
            by_cases hiS : i ∈ S
            · have hiD : i ∈ D := hSg.1 hiS
              have hiE : i ∉ E := by simp [E, hiD]
              simp only [hiD, hiS, dif_neg hiE, ↓reduceIte, true_and, iff_true]
              cases x.1 i <;> decide
            · by_cases hiD : i ∈ D
              · have hiE : i ∉ E := by simp [E, hiD]
                simp [hiD, hiS, hiE]
              · simp [hiD, hiS]
          · funext ⟨i, hi⟩
            simp [z, hi]
    have hTcard : Tset.card = Nat.choose k ((k + s) / 2) * 2 ^ (n - k) := by
      simp only [Tset, Finset.card_product, Finset.card_powersetCard, hDk, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hEc]
      rw [← hkr, Nat.choose_symm hr_le]
    rw [show (univ.filter fun z : BoolVec n => (D.filter fun i => z i ≠ x.1 i).card = r).card =
        Nat.choose k ((k + s) / 2) * 2 ^ (n - k) from hcard_bij.trans hTcard]
    push_cast
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    have hpos1 : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hpos2 : (2 : ℝ) ^ (n - k) ≠ 0 := by positivity
    dsimp only [k] at hpow hpos1 hpos2 ⊢
    rw [hpow]
    field_simp [hpos1, hpos2]
  · rw [if_neg hpar]
    have hemp : (univ.filter fun z : BoolVec n => 2 * (D.filter fun i => z i ≠ x.1 i).card + s = k) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      exact hpar ⟨by omega, by omega⟩
    simp [hemp]

/-! ## Exact Consecutive Ratio Bounds for `s ∈ {2, 3}` -/

lemma choose_step_two (s t : ℕ) :
    (s + t + 1) * (t + 1) * Nat.choose (s + 2 * t + 2) (s + t + 1) =
      (s + 2 * t + 2) * (s + 2 * t + 1) * Nat.choose (s + 2 * t) (s + t) := by
  have h1 : (s + t + 1) * Nat.choose (s + 2 * t + 2) (s + t + 1) =
      (s + 2 * t + 2) * Nat.choose (s + 2 * t + 1) (s + t) := by
    rw [mul_comm]
    simpa [Nat.add_assoc] using (Nat.add_one_mul_choose_eq (s + 2 * t + 1) (s + t)).symm
  have h2 : (t + 1) * Nat.choose (s + 2 * t + 1) (t + 1) =
      (s + 2 * t + 1) * Nat.choose (s + 2 * t) t := by
    rw [mul_comm]
    simpa [Nat.add_assoc] using (Nat.add_one_mul_choose_eq (s + 2 * t) t).symm
  have hsym1 : Nat.choose (s + 2 * t + 1) (t + 1) = Nat.choose (s + 2 * t + 1) (s + t) := by
    rw [← Nat.choose_symm (by omega : t + 1 ≤ s + 2 * t + 1)]
    congr 1; omega
  have hsym2 : Nat.choose (s + 2 * t) t = Nat.choose (s + 2 * t) (s + t) := by
    rw [← Nat.choose_symm (by omega : t ≤ s + 2 * t)]
    congr 1; omega
  rw [hsym1, hsym2] at h2
  calc (s + t + 1) * (t + 1) * Nat.choose (s + 2 * t + 2) (s + t + 1)
      = (t + 1) * ((s + t + 1) * Nat.choose (s + 2 * t + 2) (s + t + 1)) := by ring
    _ = (t + 1) * ((s + 2 * t + 2) * Nat.choose (s + 2 * t + 1) (s + t)) := by rw [h1]
    _ = (s + 2 * t + 2) * ((t + 1) * Nat.choose (s + 2 * t + 1) (s + t)) := by ring
    _ = (s + 2 * t + 2) * ((s + 2 * t + 1) * Nat.choose (s + 2 * t) (s + t)) := by rw [h2]
    _ = (s + 2 * t + 2) * (s + 2 * t + 1) * Nat.choose (s + 2 * t) (s + t) := by ring

lemma p_s_step_le {s t : ℕ} (hdec : (s + 2 * t + 2) * (s + 2 * t + 1) ≤ 4 * (s + t + 1) * (t + 1)) :
    p_s s (s + 2 * t + 2) ≤ p_s s (s + 2 * t) := by
  unfold p_s
  rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
  have hd1 : (s + 2 * t + 2 + s) / 2 = s + t + 1 := by omega
  have hd2 : (s + 2 * t + s) / 2 = s + t := by omega
  rw [hd1, hd2]
  have hstep : ((s + t + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) *
        (Nat.choose (s + 2 * t + 2) (s + t + 1) : ℝ) =
      ((s + 2 * t + 2 : ℕ) : ℝ) * ((s + 2 * t + 1 : ℕ) : ℝ) *
        (Nat.choose (s + 2 * t) (s + t) : ℝ) := by
    exact_mod_cast choose_step_two s t
  have hdec_r : ((s + 2 * t + 2 : ℕ) : ℝ) * ((s + 2 * t + 1 : ℕ) : ℝ) ≤
      4 * ((s + t + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) := by
    exact_mod_cast hdec
  have hpos_st : (0 : ℝ) < ((s + t + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) := by positivity
  have hpow : (2 : ℝ) ^ (s + 2 * t + 2) = 4 * (2 : ℝ) ^ (s + 2 * t) := by
    rw [pow_add]; ring
  rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hch_nn : (0 : ℝ) ≤ (Nat.choose (s + 2 * t) (s + t) : ℝ) := Nat.cast_nonneg _
  have hle_ch : (Nat.choose (s + 2 * t + 2) (s + t + 1) : ℝ) ≤
      4 * (Nat.choose (s + 2 * t) (s + t) : ℝ) := by
    nlinarith
  nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (s + 2 * t) by positivity]

/-- Exact ratio bound at `s = 2`: `p_2(k) / p_2(2) ≤ 1` for all `k > 2`. -/
theorem p2_ratio_le_one {k : ℕ} (_hk : 2 < k) :
    p_s 2 k / p_s 2 2 ≤ 1 := by
  have hpos : 0 < p_s 2 2 := by rw [p_s_self]; norm_num
  rw [div_le_one hpos]
  by_cases hpar : 2 ≤ k ∧ k % 2 = 2 % 2
  · obtain ⟨t, rfl⟩ : ∃ t, k = 2 + 2 * t := ⟨(k - 2) / 2, by omega⟩
    have hmono : ∀ m : ℕ, p_s 2 (2 + 2 * m) ≤ p_s 2 2 := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        have hstep : p_s 2 (2 + 2 * (m + 1)) ≤ p_s 2 (2 + 2 * m) := by
          simpa [Nat.mul_succ, Nat.add_assoc] using
            p_s_step_le (s := 2) (t := m) (by nlinarith)
        exact hstep.trans ih
    exact hmono t
  · unfold p_s; rw [if_neg hpar]; exact hpos.le

/-- Exact ratio bound at `s = 3`: `p_3(k) / p_3(3) ≤ 21 / 16` for all `k > 3`. -/
theorem p3_ratio_le_21_over_16 {k : ℕ} (_hk : 3 < k) :
    p_s 3 k / p_s 3 3 ≤ 21 / 16 := by
  have hpos : 0 < p_s 3 3 := by rw [p_s_self]; norm_num
  have hp3_3 : p_s 3 3 = 1 / 8 := by rw [p_s_self]; norm_num
  have hp3_5 : p_s 3 5 = 5 / 32 := by
    unfold p_s; norm_num [Nat.choose]
  have hp3_7 : p_s 3 7 = 21 / 128 := by
    unfold p_s; norm_num [Nat.choose]
  rw [div_le_iff₀ hpos, hp3_3]
  by_cases hpar : 3 ≤ k ∧ k % 2 = 3 % 2
  · obtain ⟨t, rfl⟩ : ∃ t, k = 3 + 2 * t := ⟨(k - 3) / 2, by omega⟩
    have hle_21 : ∀ m : ℕ, p_s 3 (3 + 2 * m) ≤ 21 / 128 := by
      intro m
      match m with
      | 0 => linarith [hp3_3]
      | 1 => linarith [hp3_5]
      | 2 => linarith [hp3_7]
      | m' + 3 =>
        have htail : ∀ j : ℕ, p_s 3 (3 + 2 * (j + 2)) ≤ p_s 3 7 := by
          intro j
          induction j with
          | zero => exact le_rfl
          | succ j ih =>
            have hstep : p_s 3 (3 + 2 * (j + 1 + 2)) ≤ p_s 3 (3 + 2 * (j + 2)) := by
              simpa [Nat.mul_add, Nat.add_assoc] using
                p_s_step_le (s := 3) (t := j + 2) (by nlinarith)
            exact hstep.trans ih
        have := htail (m' + 1)
        have heq : 3 + 2 * (m' + 1 + 2) = 3 + 2 * (m' + 3) := by omega
        rw [heq] at this
        linarith [hp3_7]
    linarith [hle_21 t]
  · unfold p_s; rw [if_neg hpar]; norm_num

/-- Ratio bound `p_s(k) / p_s(s) ≤ k / s` for `s ∈ {2, 3}` and all `k > s`. -/
theorem ps_ratio_le_k_over_s {s k : ℕ} (hs : s = 2 ∨ s = 3) (hk : s < k) :
    p_s s k / p_s s s ≤ (k : ℝ) / (s : ℝ) := by
  rcases hs with rfl | rfl
  · calc p_s 2 k / p_s 2 2 ≤ 1 := p2_ratio_le_one hk
      _ ≤ (k : ℝ) / 2 := by
        have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
        linarith
  · by_cases hk5 : k ≤ 6
    · have hp3_3 : p_s 3 3 = 1 / 8 := by rw [p_s_self]; norm_num
      have hcases : k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases hcases with rfl | rfl | rfl
      · unfold p_s; norm_num
      · have hp3_5 : p_s 3 5 = 5 / 32 := by unfold p_s; norm_num [Nat.choose]
        rw [hp3_5, hp3_3]; norm_num
      · unfold p_s; norm_num
    · have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 7 ≤ k by omega)
      calc p_s 3 k / p_s 3 3 ≤ 21 / 16 := p3_ratio_le_21_over_16 hk
        _ ≤ (k : ℝ) / 3 := by linarith

/-! ## Symmetric Stratum Witnesses, Averaging Identity (Eq. (3.4)), and Caps -/

/-- Symmetric Hamming-stratum witness `W = -Λ 1_{Q_1} + c_s 1_{Q_s} - ∑_{k=s+1}^n c_k 1_{Q_k}`. -/
def symStratumW {n : ℕ} (f : BoolFunc n) (s : ℕ) (Λ : ℝ) (c : ℕ → ℝ) :
    Matrix (PosSet f) (NegSet f) ℝ :=
  fun x y =>
    let d := hammingDist x.1 y.1
    if d = 1 then -Λ
    else if d = s then c s
    else if s < d then -c d
    else 0

lemma matInner_symStratumW_eq {n : ℕ} (f : BoolFunc n) {s : ℕ} (hs : 2 ≤ s)
    (Λ : ℝ) (c : ℕ → ℝ) (R : Matrix (PosSet f) (NegSet f) ℝ) :
    matInner (symStratumW f s Λ c) R =
      -Λ * mu_k f 1 R + c s * mu_k f s R -
        ∑ k ∈ Finset.Icc (s + 1) n, c k * mu_k f k R := by
  unfold matInner
  rw [← Fintype.sum_prod_type (fun p : PosSet f × NegSet f => symStratumW f s Λ c p.1 p.2 * R p.1 p.2)]
  have hpart : (univ : Finset (PosSet f × NegSet f)) =
      (Finset.Icc 1 n).biUnion (fun k => Q_k f k) := by
    ext p
    simp only [mem_univ, mem_biUnion, mem_Icc, Q_k, mem_filter, true_and, true_iff]
    exact ⟨hammingDist p.1.1 p.2.1,
      ⟨hammingDist_pos_of_pos_neg p.1 p.2, hammingDist_le p.1.1 p.2.1⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) (fun k => Q_k f k) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun, Q_k]
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; exact hne (h1.symm.trans h2)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      (∑ p ∈ Q_k f k, symStratumW f s Λ c p.1 p.2 * R p.1 p.2) =
      (if k = 1 then -Λ * mu_k f 1 R
       else if k = s then c s * mu_k f s R
       else if s < k then -c k * mu_k f k R
       else 0) := by
    intro k _
    have hconst : ∀ p ∈ Q_k f k,
        symStratumW f s Λ c p.1 p.2 * R p.1 p.2 =
        (if k = 1 then -Λ else if k = s then c s else if s < k then -c k else 0) * R p.1 p.2 := by
      intro p hp
      simp only [Q_k, mem_filter, mem_univ, true_and] at hp
      simp only [symStratumW, hp]
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
    change _ * mu_k f k R = _
    split_ifs with h1 h2
    · subst h1; ring
    · subst h2; ring
    · ring
    · ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hsn : s ≤ n
  · have hsplit1 : Finset.Icc 1 n = insert 1 (insert s (Finset.Icc 2 (s - 1) ∪ Finset.Icc (s + 1) n)) := by
      ext k; simp only [mem_Icc, mem_insert, mem_union]; omega
    have h1_not : 1 ∉ insert s (Finset.Icc 2 (s - 1) ∪ Finset.Icc (s + 1) n) := by
      simp only [mem_insert, mem_union, mem_Icc]; omega
    have hs_not : s ∉ Finset.Icc 2 (s - 1) ∪ Finset.Icc (s + 1) n := by
      simp only [mem_union, mem_Icc]; omega
    have hdisj_mid : Disjoint (Finset.Icc 2 (s - 1)) (Finset.Icc (s + 1) n) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [mem_Icc] at hk1 hk2; omega
    rw [hsplit1, Finset.sum_insert h1_not, Finset.sum_insert hs_not,
      Finset.sum_union hdisj_mid]
    have hmid_zero : (∑ k ∈ Finset.Icc 2 (s - 1),
        if k = 1 then -Λ * mu_k f 1 R
        else if k = s then c s * mu_k f s R
        else if s < k then -c k * mu_k f k R else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [mem_Icc] at hk
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have htail_eq : (∑ k ∈ Finset.Icc (s + 1) n,
        if k = 1 then -Λ * mu_k f 1 R
        else if k = s then c s * mu_k f s R
        else if s < k then -c k * mu_k f k R else 0) =
        -(∑ k ∈ Finset.Icc (s + 1) n, c k * mu_k f k R) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [mem_Icc] at hk
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      ring
    rw [if_pos rfl, if_neg (by omega), if_pos rfl, hmid_zero, htail_eq]
    ring
  · -- Note: if `s > n`, then `Q_s = ∅` and `Icc (s+1) n = ∅`.
    have hQs_emp : Q_k f s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [Q_k, mem_filter, mem_univ, true_and] at hp
      have := hammingDist_le p.1.1 p.2.1; omega
    have hIcc_emp : Finset.Icc (s + 1) n = ∅ := by
      rw [Finset.Icc_eq_empty_iff]; omega
    rw [hIcc_emp, Finset.sum_empty]
    have hmus : mu_k f s R = 0 := by simp [mu_k, hQs_emp]
    rw [hmus, mul_zero, add_zero, sub_zero]
    by_cases hn0 : n = 0
    · subst hn0
      have hQ1 : Q_k f 1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        simp only [Q_k, mem_filter, mem_univ, true_and] at hp
        have := hammingDist_le p.1.1 p.2.1; omega
      simp [mu_k, hQ1]
    · have h1_mem : 1 ∈ Finset.Icc 1 n := by simp [mem_Icc]; omega
      rw [Finset.sum_eq_single 1]
      · simp
      · intro k hk hne
        simp only [mem_Icc] at hk
        rw [if_neg hne, if_neg (by omega), if_neg (by omega)]
      · intro h; exact absurd h1_mem h

/-- Averaging inequality (Eq. (3.4)) over uniform `z ∈ {0, 1}^n` for slice rectangles. -/
theorem slice_averaging_ineq {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) (f : BoolFunc n)
    {ε : ℝ} (hε1 : ε ≤ 1)
    (L : Set (Matrix (PosSet f) (NegSet f) ℝ))
    (hL_sub : L ⊆ RankOneBox (shiftedMat f ε))
    (hL_Q1 : ∀ R ∈ RankOneBox (shiftedMat f ε), mu_k f 1 R = 0 → R ∈ L)
    (Λ : ℝ) (c : ℕ → ℝ) :
    let W := symStratumW f s Λ c
    ((s : ℝ) - ε) * (p_s s s * (c s * ((Q_k f s).card : ℝ)) -
        ∑ k ∈ Finset.Icc (s + 1) n, p_s s k * (c k * ((Q_k f k).card : ℝ))) ≤
      ((n - s + 1 : ℕ) : ℝ) * alphaL L W := by
  intro W
  have hse_nn : 0 ≤ (s : ℝ) - ε := by
    have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hpointwise : ∀ z : BoolVec n,
      (∑ m ∈ Finset.range (n - s + 1), matInner W (((s : ℝ) - ε) • sliceRect f s z m)) ≤
      ((n - s + 1 : ℕ) : ℝ) * alphaL L W := by
    intro z
    calc _ ≤ ∑ _m ∈ Finset.range (n - s + 1), alphaL L W := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hbox := sliceRect_scaled_mem_box f hs hε1 z m
          have hmu1 : mu_k f 1 (((s : ℝ) - ε) • sliceRect f s z m) = 0 := by
            rw [mu_k_smul, sliceRect_Q1_free f hs z m, mul_zero]
          exact matInner_le_alphaL hL_sub (hL_Q1 _ hbox hmu1) W
      _ = ((n - s + 1 : ℕ) : ℝ) * alphaL L W := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have havg_le : (∑ z : BoolVec n, ∑ m ∈ Finset.range (n - s + 1),
        matInner W (((s : ℝ) - ε) • sliceRect f s z m)) / (2 : ℝ) ^ n ≤
      ((n - s + 1 : ℕ) : ℝ) * alphaL L W := by
    rw [div_le_iff₀ hpow_pos]
    calc _ ≤ ∑ _z : BoolVec n, ((n - s + 1 : ℕ) : ℝ) * alphaL L W :=
          Finset.sum_le_sum fun z _ => hpointwise z
      _ = ((n - s + 1 : ℕ) : ℝ) * alphaL L W * (2 : ℝ) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  -- Evaluate the average matrix `A := (1 / 2^n) ∑_{z,m} sliceRect f s z m`.
  let A : Matrix (PosSet f) (NegSet f) ℝ :=
    fun x y => p_s s (hammingDist x.1 y.1)
  have havg_eq : (∑ z : BoolVec n, ∑ m ∈ Finset.range (n - s + 1),
        matInner W (((s : ℝ) - ε) • sliceRect f s z m)) / (2 : ℝ) ^ n =
      ((s : ℝ) - ε) * matInner W A := by
    simp_rw [matInner_smul_right, ← Finset.mul_sum, mul_div_assoc]
    congr 1
    simp only [matInner]
    -- Swap sums over `z, m` and `x, y`.
    have hswap : (∑ z : BoolVec n, ∑ m ∈ Finset.range (n - s + 1),
          ∑ x : PosSet f, ∑ y : NegSet f, W x y * sliceRect f s z m x y) =
        ∑ x : PosSet f, ∑ y : NegSet f, W x y *
          (∑ z : BoolVec n, ∑ m ∈ Finset.range (n - s + 1), sliceRect f s z m x y) := by
      have h1 : ∀ z, (∑ m ∈ Finset.range (n - s + 1), ∑ x : PosSet f, ∑ y : NegSet f,
            W x y * sliceRect f s z m x y) =
          ∑ x : PosSet f, ∑ y : NegSet f, ∑ m ∈ Finset.range (n - s + 1),
            W x y * sliceRect f s z m x y := fun z => by
        trans (∑ x : PosSet f, ∑ m ∈ Finset.range (n - s + 1), ∑ y : NegSet f,
            W x y * sliceRect f s z m x y)
        · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      simp_rw [h1]
      trans (∑ x : PosSet f, ∑ z : BoolVec n, ∑ y : NegSet f,
          ∑ m ∈ Finset.range (n - s + 1), W x y * sliceRect f s z m x y)
      · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp_rw [← Finset.mul_sum]
    rw [hswap, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_div_assoc, sliceRect_avg_z hsn f x y]
  have hWA : matInner W A =
      p_s s s * (c s * ((Q_k f s).card : ℝ)) -
        ∑ k ∈ Finset.Icc (s + 1) n, p_s s k * (c k * ((Q_k f k).card : ℝ)) := by
    rw [matInner_symStratumW_eq f hs Λ c A]
    have hmuA : ∀ k : ℕ, mu_k f k A = p_s s k * ((Q_k f k).card : ℝ) := by
      intro k
      unfold mu_k
      have hconst : ∀ p ∈ Q_k f k, A p.1 p.2 = p_s s k := by
        intro p hp
        simp only [Q_k, mem_filter, mem_univ, true_and] at hp
        simp only [A, hp]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hp1 : p_s s 1 = 0 := by unfold p_s; rw [if_neg (by omega)]
    rw [hmuA 1, hp1, zero_mul, mul_zero, zero_add, hmuA s]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hmuA k]; ring
  rw [havg_eq, hWA] at havg_le
  exact havg_le

/-- Theorem 3.7(1): direct cap across all `ε ∈ (0, 1]` for symmetric stratum witnesses
with positive stratum `s ∈ {2, 3}` (`4(n-1)` at `s=2` and `8(n-2)` at `s=3`). -/
theorem theorem_3_7_direct_cap {n s : ℕ} (hs : s = 2 ∨ s = 3) (hsn : s ≤ n)
    (f : BoolFunc n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (L : Set (Matrix (PosSet f) (NegSet f) ℝ))
    (hL_sub : L ⊆ RankOneBox (shiftedMat f ε))
    (hL_Q1 : ∀ R ∈ RankOneBox (shiftedMat f ε), mu_k f 1 R = 0 → R ∈ L)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (c : ℕ → ℝ) (hcs : 0 < c s) (hck : ∀ k, s < k → 0 ≤ c k) :
    let W := symStratumW f s Λ c
    matInner W (shiftedMat f ε) ≤ (2 : ℝ) ^ s * ((n - s + 1 : ℕ) : ℝ) * alphaL L W ∧
    (0 < alphaL L W →
      matInner W (shiftedMat f ε) / alphaL L W ≤
        if s = 2 then 4 * ((n : ℝ) - 1) else 8 * ((n : ℝ) - 2)) := by
  intro W
  have hs2 : 2 ≤ s := by rcases hs with rfl | rfl <;> omega
  have hse_pos : 0 < (s : ℝ) - ε := by
    have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have havg := slice_averaging_ineq hs2 hsn f hε1 L hL_sub hL_Q1 Λ c
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hp_self : p_s s s = 1 / (2 : ℝ) ^ s := p_s_self s
  have hWM_le : (1 / (2 : ℝ) ^ s) * matInner W (shiftedMat f ε) ≤
      ((n - s + 1 : ℕ) : ℝ) * alphaL L W := by
    have hWM_eq : matInner W (shiftedMat f ε) =
        -Λ * ((1 - ε) * ((Q_k f 1).card : ℝ)) +
        c s * (((s : ℝ) - ε) * ((Q_k f s).card : ℝ)) -
        ∑ k ∈ Finset.Icc (s + 1) n, c k * (((k : ℝ) - ε) * ((Q_k f k).card : ℝ)) := by
      rw [matInner_symStratumW_eq f hs2 Λ c (shiftedMat f ε)]
      simp_rw [mu_k_shiftedMat]
      norm_num
    have hlam_nonpos : -Λ * ((1 - ε) * ((Q_k f 1).card : ℝ)) ≤ 0 := by
      have : 0 ≤ Λ * ((1 - ε) * ((Q_k f 1).card : ℝ)) :=
        mul_nonneg hΛ (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      linarith
    have htail : ∑ k ∈ Finset.Icc (s + 1) n,
          ((s : ℝ) - ε) * p_s s k * (c k * ((Q_k f k).card : ℝ)) ≤
        ∑ k ∈ Finset.Icc (s + 1) n,
          (1 / (2 : ℝ) ^ s) * (c k * (((k : ℝ) - ε) * ((Q_k f k).card : ℝ))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      simp only [mem_Icc] at hk
      have hks : s < k := by omega
      have hrat := ps_ratio_le_k_over_s hs hks
      have hke_ratio : (k : ℝ) / (s : ℝ) ≤ ((k : ℝ) - ε) / ((s : ℝ) - ε) := by
        rw [div_le_div_iff₀ hs_pos hse_pos]
        have hks_r : (s : ℝ) < (k : ℝ) := by exact_mod_cast hks
        nlinarith
      have hpk_le : p_s s k ≤ (1 / (2 : ℝ) ^ s) * (((k : ℝ) - ε) / ((s : ℝ) - ε)) := by
        have h1 : p_s s k / (1 / (2 : ℝ) ^ s) ≤ ((k : ℝ) - ε) / ((s : ℝ) - ε) := by
          rw [← hp_self]; exact hrat.trans hke_ratio
        have h2 := (div_le_iff₀ (show (0 : ℝ) < 1 / (2 : ℝ) ^ s by positivity)).mp h1
        linarith
      have hmul : ((s : ℝ) - ε) * p_s s k ≤ (1 / (2 : ℝ) ^ s) * ((k : ℝ) - ε) := by
        have h2 := mul_le_mul_of_nonneg_left hpk_le hse_pos.le
        have hcancel : ((s : ℝ) - ε) * ((1 / (2 : ℝ) ^ s) * (((k : ℝ) - ε) / ((s : ℝ) - ε))) =
            (1 / (2 : ℝ) ^ s) * ((k : ℝ) - ε) := by field_simp [hse_pos.ne']
        linarith
      have hw_nn : 0 ≤ c k * ((Q_k f k).card : ℝ) := mul_nonneg (hck k hks) (Nat.cast_nonneg _)
      have h3 := mul_le_mul_of_nonneg_right hmul hw_nn
      linarith [show (1 / (2 : ℝ) ^ s) * ((k : ℝ) - ε) * (c k * ((Q_k f k).card : ℝ)) =
        (1 / (2 : ℝ) ^ s) * (c k * (((k : ℝ) - ε) * ((Q_k f k).card : ℝ))) by ring]
    have havg' : (1 / (2 : ℝ) ^ s) * (c s * (((s : ℝ) - ε) * ((Q_k f s).card : ℝ))) -
        ∑ k ∈ Finset.Icc (s + 1) n, ((s : ℝ) - ε) * p_s s k * (c k * ((Q_k f k).card : ℝ)) ≤
        ((n - s + 1 : ℕ) : ℝ) * alphaL L W := by
      rw [mul_sub, Finset.mul_sum, hp_self] at havg
      have heq1 : ((s : ℝ) - ε) * (1 / (2 : ℝ) ^ s * (c s * ((Q_k f s).card : ℝ))) =
          (1 / (2 : ℝ) ^ s) * (c s * (((s : ℝ) - ε) * ((Q_k f s).card : ℝ))) := by ring
      have heq2 : (∑ k ∈ Finset.Icc (s + 1) n,
            ((s : ℝ) - ε) * (p_s s k * (c k * ((Q_k f k).card : ℝ)))) =
          ∑ k ∈ Finset.Icc (s + 1) n,
            ((s : ℝ) - ε) * p_s s k * (c k * ((Q_k f k).card : ℝ)) :=
        Finset.sum_congr rfl fun k _ => by ring
      linarith
    rw [hWM_eq]
    have hdist : (1 / (2 : ℝ) ^ s) *
        (-Λ * ((1 - ε) * ((Q_k f 1).card : ℝ)) +
         c s * (((s : ℝ) - ε) * ((Q_k f s).card : ℝ)) -
         ∑ k ∈ Finset.Icc (s + 1) n, c k * (((k : ℝ) - ε) * ((Q_k f k).card : ℝ))) =
        (1 / (2 : ℝ) ^ s) * (-Λ * ((1 - ε) * ((Q_k f 1).card : ℝ))) +
        (1 / (2 : ℝ) ^ s) * (c s * (((s : ℝ) - ε) * ((Q_k f s).card : ℝ))) -
        ∑ k ∈ Finset.Icc (s + 1) n,
          (1 / (2 : ℝ) ^ s) * (c k * (((k : ℝ) - ε) * ((Q_k f k).card : ℝ))) := by
      rw [mul_sub, mul_add, Finset.mul_sum]
    rw [hdist]
    have hlam' : (1 / (2 : ℝ) ^ s) * (-Λ * ((1 - ε) * ((Q_k f 1).card : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hlam_nonpos
    linarith
  have hmain : matInner W (shiftedMat f ε) ≤ (2 : ℝ) ^ s * ((n - s + 1 : ℕ) : ℝ) * alphaL L W := by
    have hmul := mul_le_mul_of_nonneg_left hWM_le h2s_pos.le
    have hcancel : (2 : ℝ) ^ s * ((1 / (2 : ℝ) ^ s) * matInner W (shiftedMat f ε)) =
        matInner W (shiftedMat f ε) := by field_simp [h2s_pos.ne']
    linarith
  refine ⟨hmain, fun hα => ?_⟩
  rw [div_le_iff₀ hα]
  have hsub_cast : ((n - s + 1 : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hsn, Nat.cast_one]
  rcases hs with rfl | rfl
  · simp only [↓reduceIte]
    rw [hsub_cast] at hmain
    norm_num at hmain ⊢
    linarith
  · simp only [show ¬ (3 = 2) by decide, ↓reduceIte]
    rw [hsub_cast] at hmain
    norm_num at hmain ⊢
    linarith

/-- Theorem 3.7(2): peeled cap (`8(n-1)β` at `s = 2` and `(256/11)(n-2)β` at `s = 3`). -/
theorem theorem_3_7_peeled_cap {n s : ℕ} (hs : s = 2 ∨ s = 3) (hsn : s ≤ n)
    (f : BoolFunc n) (hQs : (Q_k f s).Nonempty) {ε β : ℝ} (_hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hβ0 : 0 < β) (_hβ1 : β ≤ 1)
    (L : Set (Matrix (PosSet f) (NegSet f) ℝ))
    (hL_sub : L ⊆ RankOneBox (shiftedMat f ε))
    (hL_Q1 : ∀ R ∈ RankOneBox (shiftedMat f ε), mu_k f 1 R = 0 → R ∈ L)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (c : ℕ → ℝ) (hcs : 0 < c s) (hck : ∀ k, s < k → 0 ≤ c k)
    (hdom : 2 * (∑ k ∈ Finset.Icc (s + 1) n, c k * ((Q_k f k).card : ℝ)) ≤
      c s * ((Q_k f s).card : ℝ))
    (H : Matrix (PosSet f) (NegSet f) ℝ) (hH_nn : IsNonneg H)
    (hH_mu : mu_k f s H ≤ β * ((s : ℝ) - ε) * ((Q_k f s).card : ℝ)) :
    let W := symStratumW f s Λ c
    0 < alphaL L W ∧
    matInner W H / alphaL L W ≤
      if s = 2 then 8 * ((n : ℝ) - 1) * β else (256 / 11 : ℝ) * ((n : ℝ) - 2) * β := by
  intro W
  have hs2 : 2 ≤ s := by rcases hs with rfl | rfl <;> omega
  have hse_pos : 0 < (s : ℝ) - ε := by
    have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    linarith
  have hQs_pos : (0 : ℝ) < ((Q_k f s).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hQs
  let ws : ℝ := c s * ((Q_k f s).card : ℝ)
  have hws_pos : 0 < ws := mul_pos hcs hQs_pos
  have hns_pos : (0 : ℝ) < ((n - s + 1 : ℕ) : ℝ) := by positivity
  let κ : ℝ := if s = 2 then 1 else 21 / 16
  have hκ_bound : ∀ k, s < k → p_s s k ≤ κ * (1 / (2 : ℝ) ^ s) := by
    intro k hks
    rcases hs with rfl | rfl
    · simp only [κ, ↓reduceIte, one_mul]
      have h1 := p2_ratio_le_one hks
      have hp2 : p_s 2 2 = 1 / (2 : ℝ) ^ 2 := p_s_self 2
      rw [hp2, div_le_one (by positivity)] at h1
      exact h1
    · simp only [κ, show ¬ (3 = 2) by decide, ↓reduceIte]
      have h1 := p3_ratio_le_21_over_16 hks
      have hp3 : p_s 3 3 = 1 / (2 : ℝ) ^ 3 := p_s_self 3
      rw [hp3, div_le_iff₀ (by positivity)] at h1
      exact h1
  have havg := slice_averaging_ineq hs2 hsn f hε1 L hL_sub hL_Q1 Λ c
  have htail_le : (∑ k ∈ Finset.Icc (s + 1) n, p_s s k * (c k * ((Q_k f k).card : ℝ))) ≤
      κ * (1 / (2 : ℝ) ^ s) * (ws / 2) := by
    calc _ ≤ ∑ k ∈ Finset.Icc (s + 1) n,
            (κ * (1 / (2 : ℝ) ^ s)) * (c k * ((Q_k f k).card : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [mem_Icc] at hk
          exact mul_le_mul_of_nonneg_right (hκ_bound k (by omega))
            (mul_nonneg (hck k (by omega)) (Nat.cast_nonneg _))
      _ = κ * (1 / (2 : ℝ) ^ s) * (∑ k ∈ Finset.Icc (s + 1) n, c k * ((Q_k f k).card : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ κ * (1 / (2 : ℝ) ^ s) * (ws / 2) := by
          apply mul_le_mul_of_nonneg_left (by linarith)
          dsimp [κ]; split_ifs <;> positivity
  have halpha_lb : ((s : ℝ) - ε) * (1 / (2 : ℝ) ^ s) * (1 - κ / 2) * ws ≤
      ((n - s + 1 : ℕ) : ℝ) * alphaL L W := by
    rw [p_s_self] at havg
    have h1 : (1 / (2 : ℝ) ^ s) * (1 - κ / 2) * ws ≤
        (1 / (2 : ℝ) ^ s) * ws - ∑ k ∈ Finset.Icc (s + 1) n, p_s s k * (c k * ((Q_k f k).card : ℝ)) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hse_pos.le
    linarith
  have h1mk_pos : 0 < 1 - κ / 2 := by dsimp [κ]; split_ifs <;> norm_num
  have halpha_pos : 0 < alphaL L W := by
    have hprod_pos : 0 < ((n - s + 1 : ℕ) : ℝ) * alphaL L W :=
      lt_of_lt_of_le (by positivity) halpha_lb
    exact (mul_pos_iff_of_pos_left hns_pos).mp hprod_pos
  have hWH_le : matInner W H ≤ β * ((s : ℝ) - ε) * ws := by
    rw [matInner_symStratumW_eq f hs2 Λ c H]
    have h1 : -Λ * mu_k f 1 H ≤ 0 := by
      have : 0 ≤ Λ * mu_k f 1 H := mul_nonneg hΛ (mu_k_nonneg f 1 hH_nn)
      linarith
    have h2 : 0 ≤ ∑ k ∈ Finset.Icc (s + 1) n, c k * mu_k f k H :=
      Finset.sum_nonneg fun k hk => by
        simp only [mem_Icc] at hk
        exact mul_nonneg (hck k (by omega)) (mu_k_nonneg f k hH_nn)
    have h3 : c s * mu_k f s H ≤ β * ((s : ℝ) - ε) * ws := by
      have := mul_le_mul_of_nonneg_left hH_mu hcs.le
      dsimp [ws]; linarith
    linarith
  have hsub_cast : ((n - s + 1 : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hsn, Nat.cast_one]
  refine ⟨halpha_pos, ?_⟩
  rw [div_le_iff₀ halpha_pos]
  rcases hs with rfl | rfl
  · simp only [↓reduceIte, κ] at halpha_lb ⊢
    rw [hsub_cast] at halpha_lb
    norm_num at halpha_lb hWH_le ⊢
    nlinarith [hβ0, hWH_le, halpha_lb]
  · simp only [show ¬ (3 = 2) by decide, ↓reduceIte, κ] at halpha_lb ⊢
    rw [hsub_cast] at halpha_lb
    norm_num at halpha_lb hWH_le ⊢
    nlinarith [hβ0, hWH_le, halpha_lb]

end BarrierNotes
