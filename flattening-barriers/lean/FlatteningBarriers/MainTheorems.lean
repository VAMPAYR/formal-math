import FlatteningBarriers.LovitzLemmas
import FlatteningBarriers.SpechtAndIsotypic
import FlatteningBarriers.Theorem11
import FlatteningBarriers.Theorem14

/-!
# Unconditional Top-Level Main Theorems

This module binds all five main results of
*Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors*
(`flattening_barriers.tex`) together with zero external theorem hypotheses
(depending solely on Lean's three standard axioms `propext`, `Classical.choice`,
and `Quot.sound`):

- `optimalPotency`: the optimal linear flattening potency `Π(n_A, n_B, n_C)`;
- `linearFlattening_borderRank_bound`: `rank L(T) ≤ r * ρ` whenever `R̲(T) ≤ r`;
- `theorem_1_1_part1`: Theorem 1.1(1) (upper bound, harmonic/flat matching,
  flat-regime equality `Π = n_A n_B` for `n_C ≥ n_A n_B`, and LP primal optimality);
- `theorem_1_1_part2`: Theorem 1.1(2) (`q × n × n` specialization, equality at
  `q = 1`, and equality for every odd `q = 2p + 1` and every `n ≥ q` in the
  semigroup `ℤ_{≥0}(p + 1) + ℤ_{≥0}(2p + 1)`, including `n = q`, `n = q + 1`,
  and `n ≥ max(q, 2p^2)`, discharging `hUq` and `hSq` via `LovitzLemmas`);
- `proposition_1_2`: Proposition 1.2 (explicit rectangular tensor `T_{q,n}` with
  both inequalities in (1.3), entry-exponent bound, and threshold regimes,
  discharging `hLovitz33` via `lovitz_lemma33`);
- `corollary_1_3_part1` and `corollary_1_3_part2`: Corollary 1.3(1)-(2) expressed
  directly in terms of `optimalPotency`, together with the combined
  border-substitution certification bound for `A`-concise tensors;
- `theorem_1_4`: Theorem 1.4 (equations (1.8) and (1.9) for arbitrary
  Kronecker--Koszul diagrams `KKData` and bipartitions);
- `theorem_1_5`: Theorem 1.5 (end-to-end exact rank factorization
  `rank Φ_full(T) = χ_A χ_B χ_C * rank Φ_red(T)` and certification equivalence
  for `Π_iso(T^{⊗ k} ⊗ Id_A^{⊗ a} ⊗ Id_B^{⊗ b} ⊗ Id_C^{⊗ c})` across all 64
  bipartitions, with zero Schur--Weyl or skew-Specht hypotheses).
-/

open scoped BigOperators Matrix
open Finset Filter Topology

namespace FlatteningBarriers

noncomputable section

/-! ## Section 1: Linear flattening evaluation, border-rank inequality, and `Π(n_A, n_B, n_C)` -/

/-- Evaluation of a linear flattening `L : ℂ^{nA} ⊗ ℂ^{nB} ⊗ ℂ^{nC} → Mat_{u,v}(ℂ)`
given by its basis slices `L i j k`. -/
def evalLinFlat {nA nB nC u v : ℕ}
    (L : Fin nA → Fin nB → Fin nC → Matrix (Fin u) (Fin v) ℂ)
    (T : Tensor3 nA nB nC) : Matrix (Fin u) (Fin v) ℂ :=
  ∑ i : Fin nA, ∑ j : Fin nB, ∑ k : Fin nC, T i j k • L i j k

/-- Subadditivity and lower semicontinuity of matrix rank: if `L` has rank at most `ρ`
on every rank-one tensor and `R̲(T) ≤ r`, then `rank L(T) ≤ r * ρ`. -/
theorem linearFlattening_borderRank_bound {nA nB nC u v r ρ : ℕ}
    (L : Fin nA → Fin nB → Fin nC → Matrix (Fin u) (Fin v) ℂ)
    (hrho : ∀ (a : Fin nA → ℂ) (b : Fin nB → ℂ) (c : Fin nC → ℂ),
      (evalLinFlat L (rankOne a b c)).rank ≤ ρ)
    {T : Tensor3 nA nB nC} (hT : borderRankLe r T) :
    (evalLinFlat L T).rank ≤ r * ρ := by
  classical
  have hcont : Continuous (evalLinFlat L) :=
    continuous_pi fun x => continuous_pi fun y => by
      simp only [evalLinFlat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        continuous_finset_sum _ fun k _ =>
          Continuous.mul (f := fun T : Tensor3 nA nB nC => T i j k)
            ((continuous_apply k).comp ((continuous_apply j).comp (continuous_apply i)))
            continuous_const
  have hsum_rk : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin u) (Fin v) ℂ),
      (∀ t ∈ s, (f t).rank ≤ ρ) → (∑ t ∈ s, f t).rank ≤ s.card * ρ := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, add_mul, one_mul]
      have h1 := rank_add_le_add (f x) (∑ t ∈ s, f t)
      have h2 := hf x (mem_insert_self x s)
      have h3 := ih fun t ht => hf t (mem_insert_of_mem ht)
      omega
  rcases hT with ⟨seq, hr_seq, htend⟩
  have hmem : ∀ m, evalLinFlat L (seq m) ∈ {M : Matrix (Fin u) (Fin v) ℂ | M.rank ≤ r * ρ} := by
    intro m
    rcases hr_seq m with ⟨a, b, c, hseq⟩
    have hlin : evalLinFlat L (seq m) = ∑ t : Fin r, evalLinFlat L (rankOne (a t) (b t) (c t)) := by
      ext x y
      simp only [evalLinFlat, rankOne, hseq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      calc ∑ i : Fin nA, ∑ j : Fin nB, ∑ k : Fin nC, (∑ t : Fin r, a t i * b t j * c t k) * L i j k x y
          = ∑ i, ∑ j, ∑ t, ∑ k, a t i * b t j * c t k * L i j k x y := by
            simp_rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i, ∑ t, ∑ j, ∑ k, a t i * b t j * c t k * L i j k x y :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ t, ∑ i, ∑ j, ∑ k, a t i * b t j * c t k * L i j k x y := Finset.sum_comm
    rw [Set.mem_setOf_eq, hlin]
    simpa using hsum_rk univ (fun t => evalLinFlat L (rankOne (a t) (b t) (c t)))
      fun t _ => hrho (a t) (b t) (c t)
  exact (isClosed_rank_le (r * ρ)).mem_of_tendsto ((hcont.tendsto T).comp htend)
    (Eventually.of_forall hmem)

/-- Set of ratios `rank L(T) / ρ` realized by nonzero linear flattenings `L` of size
`u × v` (`u, v ≥ 1`) with rank-one bound `ρ ≥ 1`. This has the exact same supremum as
`Pot(L) = max_T rank L(T) / max_{x,y,z} rank L(x ⊗ y ⊗ z)` over all nonzero `L`. -/
def achievedPotencies (nA nB nC : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (u v ρ : ℕ) (L : Fin nA → Fin nB → Fin nC → Matrix (Fin u) (Fin v) ℂ)
    (T : Tensor3 nA nB nC),
    1 ≤ u ∧ 1 ≤ v ∧ L ≠ 0 ∧ 1 ≤ ρ ∧
    (∀ (a : Fin nA → ℂ) (b : Fin nB → ℂ) (c : Fin nC → ℂ),
      (evalLinFlat L (rankOne a b c)).rank ≤ ρ) ∧
    x = ((evalLinFlat L T).rank : ℝ) / (ρ : ℝ)}

/-- Optimal linear flattening potency `Π(n_A, n_B, n_C) := sup_{L ≠ 0} Pot(L)`. -/
def optimalPotency (nA nB nC : ℕ) : ℝ :=
  sSup (achievedPotencies nA nB nC)

private lemma achievedPotencies_nonempty {nA nB nC : ℕ} (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hC : 1 ≤ nC) :
    (achievedPotencies nA nB nC).Nonempty := by
  let L : Fin nA → Fin nB → Fin nC → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ _ _ _ => 1
  have hL : L ≠ 0 := by
    intro h
    have := congrFun (congrFun (congrFun (congrFun (congrFun h ⟨0, hA⟩) ⟨0, hB⟩) ⟨0, hC⟩) 0) 0
    simp [L] at this
  exact ⟨0, 1, 1, 1, L, 0, le_rfl, le_rfl, hL, le_rfl,
    fun _ _ _ => (Matrix.rank_le_card_width _).trans (by simp),
    by have : evalLinFlat L 0 = 0 := by simp [evalLinFlat]
       simp [this]⟩

private lemma achievedPotencies_bddAbove {nA nB nC : ℕ} (hA : 1 ≤ nA) (hAB : nA ≤ nB) (hBC : nB ≤ nC) :
    BddAbove (achievedPotencies nA nB nC) := by
  refine ⟨min ((nA : ℝ) * nB) (2 * nA * nB * nC / (nA * nB + nC)), ?_⟩
  rintro x ⟨u, v, ρ, L, T, _, _, _, hρ, hrho, rfl⟩
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ
  rw [div_le_iff₀ hρ_pos, mul_comm]
  exact theorem11_upper_bound hA hAB hBC L T rfl hrho

private lemma optimalPotency_ge_of_matrix {nA nB nC ρ : ℕ} {α β : Type}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hA : 1 ≤ nA) (hAB : nA ≤ nB) (hBC : nB ≤ nC)
    (L : Fin nA → Fin nB → Fin nC → Matrix α β ℂ)
    (T : Tensor3 nA nB nC) (hρ : 1 ≤ ρ)
    (hrho : ∀ (a : Fin nA → ℂ) (b : Fin nB → ℂ) (c : Fin nC → ℂ),
      (∑ i, ∑ j, ∑ k, (a i * b j * c k) • L i j k).rank ≤ ρ) :
    ((∑ i, ∑ j, ∑ k, T i j k • L i j k).rank : ℝ) / (ρ : ℝ) ≤ optimalPotency nA nB nC := by
  by_cases hr0 : (∑ i, ∑ j, ∑ k, T i j k • L i j k).rank = 0
  · rw [hr0, Nat.cast_zero, zero_div]
    have hmem0 : (0 : ℝ) ∈ achievedPotencies nA nB nC := by
      let L0 : Fin nA → Fin nB → Fin nC → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ _ _ _ => 1
      have hL0 : L0 ≠ 0 := by
        intro h
        have := congrFun (congrFun (congrFun (congrFun (congrFun h ⟨0, hA⟩) ⟨0, by omega⟩) ⟨0, by omega⟩) 0) 0
        simp [L0] at this
      exact ⟨1, 1, 1, L0, 0, le_rfl, le_rfl, hL0, le_rfl,
        fun _ _ _ => (Matrix.rank_le_card_width _).trans (by simp), by simp [evalLinFlat]⟩
    exact le_csSup (achievedPotencies_bddAbove hA hAB hBC) hmem0
  · have hpos : 0 < (∑ i, ∑ j, ∑ k, T i j k • L i j k).rank := Nat.pos_of_ne_zero hr0
    have hα : 1 ≤ Fintype.card α := by
      have := Matrix.rank_le_card_height (∑ i, ∑ j, ∑ k, T i j k • L i j k); omega
    have hβ : 1 ≤ Fintype.card β := by
      have := Matrix.rank_le_card_width (∑ i, ∑ j, ∑ k, T i j k • L i j k); omega
    let eα : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
    let eβ : Fin (Fintype.card β) ≃ β := (Fintype.equivFin β).symm
    let L' : Fin nA → Fin nB → Fin nC → Matrix (Fin (Fintype.card α)) (Fin (Fintype.card β)) ℂ :=
      fun i j k => (L i j k).submatrix eα eβ
    have hrank_sub : ∀ (M : Matrix α β ℂ), (M.submatrix eα eβ).rank = M.rank := fun M => by
      simp only [Matrix.rank]
      let f₁ := LinearEquiv.funCongrLeft ℂ ℂ eα
      let f₂ := LinearEquiv.funCongrLeft ℂ ℂ eβ
      have hc : Matrix.mulVecLin (M.submatrix eα eβ) =
          (f₁.toLinearMap.comp (Matrix.mulVecLin M)).comp f₂.symm.toLinearMap := by
        ext w g
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
          LinearMap.comp_apply, LinearEquiv.coe_coe, f₁, f₂, LinearEquiv.funCongrLeft_apply,
          LinearEquiv.funCongrLeft_symm]
        exact Fintype.sum_equiv eβ _ _ fun d => by simp only [LinearMap.funLeft_apply, eβ.symm_apply_apply]
      rw [hc, LinearMap.range_comp_of_range_eq_top _ f₂.symm.range, LinearMap.range_comp]
      exact f₁.finrank_map_eq _
    have hev : ∀ S : Tensor3 nA nB nC,
        evalLinFlat L' S = (∑ i, ∑ j, ∑ k, S i j k • L i j k).submatrix eα eβ := fun S => by
      ext x y; simp [evalLinFlat, L', Matrix.sum_apply]
    have hL'ne : L' ≠ 0 := by
      intro h0
      have h0r : (evalLinFlat L' T).rank = 0 := by simp [evalLinFlat, h0]
      rw [hev T, hrank_sub] at h0r
      omega
    refine le_csSup (achievedPotencies_bddAbove hA hAB hBC)
      ⟨Fintype.card α, Fintype.card β, ρ, L', T, hα, hβ, hL'ne, hρ, ?_, ?_⟩
    · intro a b c; rw [hev, hrank_sub]; exact hrho a b c
    · rw [hev, hrank_sub]

/-- Every nonzero linear flattening with exact rank-one bound `ρ` satisfies
`rank L(T) / ρ ≤ optimalPotency nA nB nC`. -/
lemma rank_div_rho_le_optimalPotency {nA nB nC u v ρ : ℕ}
    (hA : 1 ≤ nA) (hAB : nA ≤ nB) (hBC : nB ≤ nC)
    (L : Fin nA → Fin nB → Fin nC → Matrix (Fin u) (Fin v) ℂ)
    (T : Tensor3 nA nB nC) (hρ : 1 ≤ ρ)
    (hrho : ∀ (a : Fin nA → ℂ) (b : Fin nB → ℂ) (c : Fin nC → ℂ),
      (evalLinFlat L (rankOne a b c)).rank ≤ ρ) :
    ((evalLinFlat L T).rank : ℝ) / (ρ : ℝ) ≤ optimalPotency nA nB nC :=
  optimalPotency_ge_of_matrix hA hAB hBC L T hρ hrho

/-! ## Section 2: Theorem 1.1 (Rectangular linear flattening barrier) -/

/-- **Theorem 1.1(1)** (equations (1.1), flat-regime equality, and LP optimality). -/
theorem theorem_1_1_part1 {nA nB nC : ℕ} (hA : 1 ≤ nA) (hAB : nA ≤ nB) (hBC : nB ≤ nC) :
    optimalPotency nA nB nC ≤ min ((nA : ℝ) * nB) (2 * nA * nB * nC / (nA * nB + nC)) ∧
    (nC ≤ nA * nB → min ((nA : ℝ) * nB) (2 * nA * nB * nC / (nA * nB + nC)) =
      2 * nA * nB * nC / (nA * nB + nC)) ∧
    (nC = nA * nB → 2 * (nA : ℝ) * nB * nC / (nA * nB + nC) = nA * nB) ∧
    (nA * nB ≤ nC → optimalPotency nA nB nC = (nA : ℝ) * nB) ∧
    (2 ≤ nC → ∀ η : ℝ, 0 ≤ η →
      let a : ℝ := nA; let b : ℝ := nB; let c : ℝ := nC; let d := a * b + c
      let XA := (a * c + b) / d * η
      let XB := (b * c + a) / d * η
      let XC := (a * b * c + 1) / d * η
      η + XA + XB + XC = (a + 1) * (b + 1) * (c + 1) / d * η ∧
      rhsP000 a b c η XA XB XC = 0 ∧
      rhsP100 b c η XA XB XC = 0 ∧
      rhsP010 a c η XA XB XC = 0 ∧
      0 ≤ rhsP001 a b η XA XB XC ∧
      0 ≤ a * XA - η ∧ 0 ≤ b * XB - η ∧ 0 ≤ c * XC - η) := by
  have hub : optimalPotency nA nB nC ≤ min ((nA : ℝ) * nB) (2 * nA * nB * nC / (nA * nB + nC)) := by
    refine csSup_le (achievedPotencies_nonempty hA (by omega) (by omega)) ?_
    rintro x ⟨u, v, ρ, L, T, _, _, _, hρ, hrho, rfl⟩
    rw [div_le_iff₀ (by exact_mod_cast hρ : (0 : ℝ) < ρ), mul_comm]
    exact theorem11_upper_bound hA hAB hBC L T rfl hrho
  have hA_pos : (0 : ℝ) < nA := by exact_mod_cast hA
  have hB_pos : (0 : ℝ) < nB := by exact_mod_cast (by omega : 1 ≤ nB)
  have hC_pos : (0 : ℝ) < nC := by exact_mod_cast (by omega : 1 ≤ nC)
  have hd_pos : (0 : ℝ) < (nA : ℝ) * nB + nC := by positivity
  refine ⟨hub, ?_, ?_, ?_, ?_⟩
  · intro hle
    rw [min_eq_right_iff, div_le_iff₀ hd_pos]
    have hle_r : (nC : ℝ) ≤ (nA : ℝ) * nB := by exact_mod_cast hle
    have hab_nn : (0 : ℝ) ≤ (nA : ℝ) * nB := by positivity
    nlinarith
  · intro heq
    have heq_r : (nC : ℝ) = (nA : ℝ) * nB := by exact_mod_cast heq
    rw [heq_r]; field_simp [show (nA : ℝ) * nB + nA * nB ≠ 0 by positivity]; ring
  · intro hflat
    refine le_antisymm (hub.trans (min_le_left _ _)) ?_
    obtain ⟨hrho, T, hT⟩ := theorem11_flat_tight hflat
    have hge := optimalPotency_ge_of_matrix hA hAB hBC _ T le_rfl hrho
    simpa [hT] using hge
  · intro hC2 η hη
    exact lp_primal_witness (by exact_mod_cast hA) (by exact_mod_cast (by omega : 1 ≤ nB))
      (by exact_mod_cast hC2) hη

/-- Full-rank semigroup assembly for odd `q = 2p + 1` using the formalized `lovitzUq` and `lovitzS`. -/
lemma koszul_odd_semigroup_full_rank (p α β : ℕ) :
    ∃ T : Tensor3 (2 * p + 1) (α * (p + 1) + β * (2 * p + 1)) (α * (p + 1) + β * (2 * p + 1)),
      (α * (p + 1) + β * (2 * p + 1)) * Nat.choose (2 * p + 1) p ≤ (koszulFlat p T).rank := by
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
  obtain ⟨TB, hTB⟩ := hrep (lovitzS p) (lovitz_theorem52_rank p) β
  refine ⟨sharedADirectSum TA TB, ?_⟩
  have h1 := koszul_sharedADirectSum_rank (p := p) TA TB
  have h2 : (α * (p + 1) + β * (2 * p + 1)) * Nat.choose (2 * p + 1) p =
      α * (p + 1) * Nat.choose (2 * p + 1) p + β * (2 * p + 1) * Nat.choose (2 * p + 1) p := by ring
  omega

/-- **Theorem 1.1(2)** (equation (1.2), equality at `q = 1`, and equality for every odd
`q = 2p + 1` and every `n ≥ q` in `ℤ_{≥0}(p + 1) + ℤ_{≥0}(2p + 1)`, with zero external hypotheses). -/
theorem theorem_1_1_part2 :
    (∀ {q n : ℕ}, 1 ≤ q → q ≤ n →
      optimalPotency q n n ≤ 2 * (q : ℝ) / ((q : ℝ) + 1) * n ∧
      2 * (q : ℝ) / ((q : ℝ) + 1) * n = 2 * (n : ℝ) - 2 * (n : ℝ) / ((q : ℝ) + 1)) ∧
    (∀ {n : ℕ}, 1 ≤ n → optimalPotency 1 n n = (n : ℝ)) ∧
    (∀ (p n : ℕ), 2 * p + 1 ≤ n →
      (∃ α β : ℕ, n = α * (p + 1) + β * (2 * p + 1)) →
      optimalPotency (2 * p + 1) n n =
        2 * ((2 * p + 1 : ℕ) : ℝ) / (((2 * p + 1 : ℕ) : ℝ) + 1) * n) ∧
    (∀ (p n : ℕ), 2 * p + 1 ≤ n →
      (n = 2 * p + 1 ∨ n = 2 * p + 2 ∨ max (2 * p + 1) (2 * p ^ 2) ≤ n) →
      optimalPotency (2 * p + 1) n n =
        2 * ((2 * p + 1 : ℕ) : ℝ) / (((2 * p + 1 : ℕ) : ℝ) + 1) * n) := by
  have h1 : ∀ {q n : ℕ}, 1 ≤ q → q ≤ n →
      optimalPotency q n n ≤ 2 * (q : ℝ) / ((q : ℝ) + 1) * n ∧
      2 * (q : ℝ) / ((q : ℝ) + 1) * n = 2 * (n : ℝ) - 2 * (n : ℝ) / ((q : ℝ) + 1) := by
    intro q n hq hqn
    have hqnn := harmonic_qnn (by exact_mod_cast hq : (1 : ℝ) ≤ q) (by exact_mod_cast hqn : (q : ℝ) ≤ n)
    refine ⟨?_, hqnn.2⟩
    have hub := (theorem_1_1_part1 hq hqn le_rfl).1
    rwa [hqnn.1] at hub
  have h3 : ∀ (p n : ℕ), 2 * p + 1 ≤ n →
      (∃ α β : ℕ, n = α * (p + 1) + β * (2 * p + 1)) →
      optimalPotency (2 * p + 1) n n =
        2 * ((2 * p + 1 : ℕ) : ℝ) / (((2 * p + 1 : ℕ) : ℝ) + 1) * n := by
    intro p n hqn hex
    rcases hex with ⟨α, β, hn_eq⟩
    subst n
    refine le_antisymm (h1 (by omega) hqn).1 ?_
    obtain ⟨T, hT⟩ := koszul_odd_semigroup_full_rank p α β
    let m := α * (p + 1) + β * (2 * p + 1)
    let L : Fin (2 * p + 1) → Fin m → Fin m →
        Matrix (SubFin (2 * p + 1) (p + 1) × Fin m) (SubFin (2 * p + 1) p × Fin m) ℂ :=
      fun a b c ⟨J, c'⟩ ⟨I, b'⟩ =>
        if b = b' ∧ c = c' ∧ a ∉ I.1 ∧ insert a I.1 = J.1 then
          (-1 : ℂ) ^ (I.1.filter fun x => x < a).card
        else 0
    have hev : ∀ S : Tensor3 (2 * p + 1) m m,
        (∑ i, ∑ j, ∑ k, S i j k • L i j k) = koszulFlat p S := by
      intro S; ext ⟨J, c'⟩ ⟨I, b'⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, L, koszulFlat]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b' (fun j _ hj => by simp [hj]) (fun h => absurd (mem_univ _) h),
        Finset.sum_eq_single c' (fun k _ hk => by simp [hk]) (fun h => absurd (mem_univ _) h)]
      simp only [true_and, mul_ite, mul_zero]; split_ifs <;> ring
    have hρ_pos : 1 ≤ Nat.choose (2 * p) p := Nat.choose_pos (by omega)
    have hge := optimalPotency_ge_of_matrix (by omega) hqn le_rfl L T hρ_pos fun x y z => by
      rw [show (∑ i, ∑ j, ∑ k, (x i * y j * z k) • L i j k) = koszulFlat p (rankOne x y z) from hev (rankOne x y z)]
      simpa using koszul_rankOne_le (by omega) p (by omega) x y z
    rw [hev T] at hge
    have hnum : ((m * Nat.choose (2 * p + 1) p : ℕ) : ℝ) / (Nat.choose (2 * p) p : ℝ) ≤
        ((koszulFlat p T).rank : ℝ) / (Nat.choose (2 * p) p : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hT) (by positivity)
    have hpot := koszul_potency_odd p m
    have hm_cast : (m : ℝ) = (α : ℝ) * ((p : ℝ) + 1) + (β : ℝ) * (2 * (p : ℝ) + 1) := by
      dsimp only [m]; push_cast; rfl
    push_cast at hnum ⊢
    rw [hm_cast] at hpot hnum
    linarith
  refine ⟨h1, ?_, h3, ?_⟩
  · intro n hn
    have hf := (theorem_1_1_part1 le_rfl hn le_rfl).2.2.2.1 (by omega)
    simpa using hf
  · intro p n hqn hcase
    refine h3 p n hqn (sylvester_semigroup_odd p n ?_)
    rcases hcase with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (le_trans (le_max_right _ _) h))

/-! ## Section 3: Proposition 1.2 (Explicit rectangular tensors beyond `Π(q, n, n)`) -/

/-- **Proposition 1.2** (equation (1.3), zero external hypotheses: `lovitz_lemma33` is plugged in
directly, together with the explicit `2^{α(j+u+v)}` entry-exponent bound and `n ≥ 20736` regime). -/
theorem proposition_1_2 {n q e : ℕ}
    (hn : 16 ≤ n) (he4 : e ^ 4 ≤ n) (hnlt : n < (e + 1) ^ 4)
    (hq_lo : e ^ 2 ≤ q) (hq_hi : q ≤ n) :
    let mA := q / e ^ 2
    let mB := n / e ^ 2
    let Tqn : Tensor3 q n n := zeroPad
      (show mA * e ^ 2 ≤ q from Nat.div_mul_le_self q (e ^ 2))
      (show (mB * e) * e ≤ n by rw [mul_assoc, ← sq]; exact Nat.div_mul_le_self n (e ^ 2))
      (show (mB * e) * e ≤ n by rw [mul_assoc, ← sq]; exact Nat.div_mul_le_self n (e ^ 2))
      (rectExpTensor e mA mB)
    (∀ r : ℕ, borderRankLe r Tqn →
      (r : ℝ) > 2 * (n : ℝ) + q - (9 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) -
        6 * (q : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4)) ∧
    2 * (n : ℝ) + q - (9 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) -
      6 * (q : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) ≥
      2 * (n : ℝ) + q - (21 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) ∧
    (∀ i j k, Tqn i j k = 0 ∨ ∃ exp : ℕ, Tqn i j k = (2 : ℂ) ^ exp ∧ exp ≤ e ^ 2 * (mB * e + 2 * e)) ∧
    (((mB * e : ℕ) : ℝ) < (3 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4)) ∧
    (20736 ≤ n → 9 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (q : ℝ) →
      ∀ r : ℕ, borderRankLe r Tqn → (r : ℝ) > 2 * (n : ℝ) ∧ (2 * (n : ℝ)) > optimalPotency q n n) := by
  have he2 : 2 ≤ e := by
    by_contra hlt; have : e + 1 ≤ 2 := by omega
    have : (e + 1) ^ 4 ≤ 16 := (Nat.pow_le_pow_left (by omega : e + 1 ≤ 2) 4).trans (by norm_num)
    omega
  set mA := q / e ^ 2
  set mB := n / e ^ 2
  have hmA_le : mA ≤ mB := Nat.div_le_div_right hq_hi
  have hmB_ge : e ^ 2 ≤ mB := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [← sq, ← pow_mul]; exact he4)
  have hconc : 2 * e - 1 ≤ e ^ 2 ∧ mA + e ^ 2 ≤ mB * e := by
    refine ⟨?_, ?_⟩
    · zify [show 1 ≤ 2 * e by omega]; nlinarith
    · nlinarith
  have hbd : ∀ r : ℕ, borderRankLe r (zeroPad
      (show mA * e ^ 2 ≤ q from Nat.div_mul_le_self q (e ^ 2))
      (show (mB * e) * e ≤ n by rw [mul_assoc, ← sq]; exact Nat.div_mul_le_self n (e ^ 2))
      (show (mB * e) * e ≤ n by rw [mul_assoc, ← sq]; exact Nat.div_mul_le_self n (e ^ 2))
      (rectExpTensor e mA mB)) →
      (r : ℝ) > 2 * (n : ℝ) + q - (9 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) -
        6 * (q : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) := fun r hr =>
    prop12_explicit_rectangular hn he4 hnlt hq_lo hq_hi
      (fun f deg hm hh L pts => lovitz_lemma33 (by omega) f deg hm hh L pts) hr
  have hineq := (prop12_final_ineq hn he4 hnlt hq_lo hq_hi rfl rfl hconc).2
  refine ⟨hbd, hineq, ?_, prop12_mBe_bound hn he4 hnlt rfl, ?_⟩
  · intro i j k
    simp only [zeroPad]
    split_ifs with h1
    · rcases h1 with ⟨hi, hj, hk⟩
      simp only [rectExpTensor]
      split_ifs
      · right
        set p := finProdFinEquiv.symm (⟨i.1, hi⟩ : Fin (mA * e ^ 2))
        set qr := finProdFinEquiv.symm (⟨j.1, hj⟩ : Fin ((mB * e) * e))
        set rr := finProdFinEquiv.symm (⟨k.1, hk⟩ : Fin ((mB * e) * e))
        refine ⟨p.2.1 * (qr.1.1 + qr.2.1 + rr.2.1), rfl, ?_⟩
        have hp : p.2.1 ≤ e ^ 2 := le_of_lt p.2.2
        have hqr1 : qr.1.1 ≤ mB * e := le_of_lt qr.1.2
        have hqr2 : qr.2.1 ≤ e := le_of_lt qr.2.2
        have hrr2 : rr.2.1 ≤ e := le_of_lt rr.2.2
        exact Nat.mul_le_mul hp (by omega)
      · exact Or.inl rfl
    · exact Or.inl rfl
  · intro hn20 hq9 r hr
    have hr_gt := hbd r hr
    have hthr := prop12_threshold_20736 (by exact_mod_cast hn20 : (20736 : ℝ) ≤ n) hq9
    have hq1 : 1 ≤ q := by nlinarith
    have hopt := (theorem_1_1_part2.1 hq1 hq_hi).1
    have hopt2 := (theorem_1_1_part2.1 hq1 hq_hi).2
    have hpos_div : (0 : ℝ) < 2 * (n : ℝ) / ((q : ℝ) + 1) := by positivity
    have hq_exp : (q : ℝ) * (1 - 6 * (n : ℝ) ^ (-(1 : ℝ) / 4)) =
        (q : ℝ) - 6 * (q : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) := by ring
    exact ⟨by linarith, by linarith⟩

/-! ## Section 4: Corollary 1.3 (Border substitution + linear flattenings) -/

/-- **Corollary 1.3(1)** (equation (1.4)), plus its consequence for border substitution
applied to any `A`-concise tensor `T ∈ ℂ^q ⊗ ℂ^n ⊗ ℂ^n`. -/
theorem corollary_1_3_part1 {n q q' : ℕ} (hn : 2 ≤ n) (hq' : 1 ≤ q') (hqq : q' ≤ q) (hqn : q ≤ n) :
    ((q - q' : ℕ) : ℝ) + optimalPotency q' n n ≤
      if (q : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) - 1 then 2 * (q : ℝ) / ((q : ℝ) + 1) * n
      else 2 * (n : ℝ) + q - 2 * Real.sqrt (2 * (n : ℝ)) + 1 := by
  have h1 := (theorem_1_1_part2.1 hq' (le_trans hqq hqn)).1
  have h2 := cor13_single_factor (by exact_mod_cast hn : (2 : ℝ) ≤ n)
    (by exact_mod_cast hq' : (1 : ℝ) ≤ q') (by exact_mod_cast hqq : (q' : ℝ) ≤ q)
  rw [Nat.cast_sub hqq]
  linarith

/-- Operational certification form of Corollary 1.3(1): combining single-factor border
substitution (`lemma_border_substitution`) with any linear flattening `L` on `ℂ^{q'} ⊗ ℂ^n ⊗ ℂ^n`
can certify `R̲(T) > r` only for `r` strictly below the right-hand side of (1.4). -/
theorem corollary_1_3_part1_cert {n q q' u v ρ r : ℕ}
    (hn : 2 ≤ n) (hq' : 1 ≤ q') (hqq : q' ≤ q) (hqn : q ≤ n)
    (T : Tensor3 q n n) (Φ : Fin q' → Fin q → ℂ)
    (L : Fin q' → Fin n → Fin n → Matrix (Fin u) (Fin v) ℂ) (hρ : 1 ≤ ρ)
    (hrho : ∀ a b c, (evalLinFlat L (rankOne a b c)).rank ≤ ρ)
    (hcert : (r : ℝ) < ((q - q' : ℕ) : ℝ) + ((evalLinFlat L (restrictA Φ T)).rank : ℝ) / (ρ : ℝ)) :
    (r : ℝ) < if (q : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) - 1 then 2 * (q : ℝ) / ((q : ℝ) + 1) * n
      else 2 * (n : ℝ) + q - 2 * Real.sqrt (2 * (n : ℝ)) + 1 := by
  have h1 := rank_div_rho_le_optimalPotency hq' (le_trans hqq hqn) le_rfl L (restrictA Φ T) hρ hrho
  have h2 := corollary_1_3_part1 hn hq' hqq hqn
  linarith

/-- **Corollary 1.3(2)** (equations (1.5) and (1.6)) stated directly for `optimalPotency`. -/
theorem corollary_1_3_part2 {n qA qB qC : ℕ}
    (hn : 2 ≤ n) (hA : 1 ≤ qA) (hAB : qA ≤ qB) (hBC : qB ≤ qC) (hCn : qC ≤ n) :
    ((n - qA : ℤ) + (n - qB) + (n - qC) + ⌈optimalPotency qA qB qC⌉) ≤ 4 * (n : ℤ) - 4 ∧
    ((n - qA : ℕ) : ℝ) + ((n - qB : ℕ) : ℝ) + ((n - qC : ℕ) : ℝ) + optimalPotency qA qB qC ≤
      3 * (n : ℝ) + qC - 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) * (qC : ℝ) ^ ((2 : ℝ) / 3) +
        2 * Real.sqrt (qC : ℝ) := by
  have hub := (theorem_1_1_part1 hA hAB hBC).1
  refine ⟨cor13_three_factor_ceil hn hA hAB hBC hCn hub, ?_⟩
  have hreal := cor13_three_factor_real (n := (n : ℝ))
    (by exact_mod_cast hA : (1 : ℝ) ≤ qA)
    (by exact_mod_cast (by omega : 1 ≤ qB) : (1 : ℝ) ≤ qB)
    (by exact_mod_cast (by omega : 1 ≤ qC) : (1 : ℝ) ≤ qC)
  have hsubA : ((n - qA : ℕ) : ℝ) = (n : ℝ) - qA := Nat.cast_sub (by omega)
  have hsubB : ((n - qB : ℕ) : ℝ) = (n : ℝ) - qB := Nat.cast_sub (by omega)
  have hsubC : ((n - qC : ℕ) : ℝ) = (n : ℝ) - qC := Nat.cast_sub hCn
  rw [hsubA, hsubB, hsubC]
  linarith [hub.trans (min_le_right _ _)]

/-! ## Section 5: Theorems 1.4 and 1.5 (re-exported unconditionally) -/

/-- **Theorem 1.4** (equations (1.8) and (1.9)): universal Kronecker--Koszul ratio and
border-rank certificate ceiling. -/
theorem theorem_1_4 {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (D : KKData n k)
    (side : D.Edge → Bool) (T : Fin n → Fin n → Fin n → ℂ)
    (J : ∀ b : D.Block, D.FPlus b → D.FMinus b → ({t // t ∈ D.blockSet b} → Fin n) → ℂ) :
    ((D.flattening side T J).rank : ℝ) / (D.denom : ℝ) <
      (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k ∧
    (∀ r : ℕ, 1 ≤ r →
      (Fintype.card (D.kkGraph.Coloring (Fin r)) : ℝ) * (D.denom : ℝ) <
        ((D.flattening side T J).rank : ℝ) →
      (r : ℝ) < 2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2 + (k : ℝ) - 1) :=
  ⟨D.theorem14_ratio hn hk side T J, fun _ hr hc => D.theorem14_border_rank hn hk hr side T J hc⟩

/-- **Theorem 1.5** (exact rank factorization and certification equivalence for arbitrary
isotypic Kronecker--Young flattenings across all 64 bipartitions, with zero external hypotheses). -/
theorem theorem_1_5 {nA nB nC k a b c : ℕ}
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
        (∀ T' ∈ S, (Φ_red T').rank < (Φ_red T).rank)) :=
  theorem15_end_to_end α β γ lam mu nu side

end

end FlatteningBarriers
