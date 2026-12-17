import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Theorem 1.4: Universal Bound for Kronecker--Koszul Flattenings

This file gives a complete, self-contained formalization (zero `sorry`, zero custom
axioms) of Lemma 5.1 and Theorem 1.4 of
*Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors*:
- Exact Kronecker--Koszul tensor definition `contractTensor` (with `wedgeBlock`
  encoding equation (2.3)) and its classical flattening `flattening`;
- Exact falling-factorial ratios (equation (5.1)) and the ambient bound (5.2);
- Lemma 5.1 (`lemma_mincut`): explicit contraction-graph cut factorization
  `Phi = L2 * L1` and bound (5.3);
- Strict convexity of `u ↦ log (1 + exp u)` on `[-log n, 0]`, unique maximum of `ψ`
  at `S = 2k`, and equation (1.8) (`theorem14_ratio`);
- Chromatic-polynomial bound `(r - k + 1)^k ≤ F_G(r)` via `SimpleGraph.Coloring`
  and equation (1.9) (`theorem14_border_rank`).
-/

open scoped BigOperators
open Finset

namespace FlatteningBarriers

/-! ## Section 1: Falling-factorial identities (equation (5.1)) -/

/-- Falling-factorial product `∏_{ℓ=0}^{c-1} (a - ℓ) = a.descFactorial c`. -/
lemma prod_sub_eq_descFactorial (a c : ℕ) :
    ∏ ℓ ∈ range c, (a - ℓ) = Nat.descFactorial a c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [prod_range_succ, ih, Nat.descFactorial_succ]
    ring

/-- Equation (5.1a) in `ℕ`: `C(n, d + c) * ∏_{ℓ<c} (d + c - ℓ) = C(n - c, d) * ∏_{ℓ<c} (n - ℓ)`. -/
lemma choose_ratio_primal_nat {n c d : ℕ} (_h : d + c ≤ n) :
    Nat.choose n (d + c) * (d + c).descFactorial c =
      Nat.choose (n - c) d * n.descFactorial c := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose n c
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (d + c) c
  have h3 := Nat.choose_mul (n := n) (k := d + c) (s := c) (by omega)
  have hsub : d + c - c = d := by omega
  rw [hsub] at h3
  -- `C(n, d+c) * C(d+c, c) = C(n, c) * C(n-c, d)`
  have hmul := congrArg (fun x => c.factorial * x) h3
  dsimp only at hmul
  calc Nat.choose n (d + c) * (d + c).descFactorial c
      = Nat.choose n (d + c) * (c.factorial * Nat.choose (d + c) c) := by rw [h2]
    _ = c.factorial * (Nat.choose n (d + c) * Nat.choose (d + c) c) := by ring
    _ = c.factorial * (Nat.choose n c * Nat.choose (n - c) d) := hmul
    _ = Nat.choose (n - c) d * (c.factorial * Nat.choose n c) := by ring
    _ = Nat.choose (n - c) d * n.descFactorial c := by rw [h1]

/-- Equation (5.1b) in `ℕ`: `C(n, d) * ∏_{ℓ<c} (n - d - ℓ) = C(n - c, d) * ∏_{ℓ<c} (n - ℓ)`. -/
lemma choose_ratio_dual_nat {n c d : ℕ} (h : d + c ≤ n) :
    Nat.choose n d * (n - d).descFactorial c =
      Nat.choose (n - c) d * n.descFactorial c := by
  have h1 := choose_ratio_primal_nat (n := n) (c := c) (d := n - c - d) (by omega)
  have ha : n - c - d + c = n - d := by omega
  rw [ha, Nat.choose_symm (by omega : d ≤ n), Nat.choose_symm (by omega : d ≤ n - c)] at h1
  exact h1

lemma descFactorial_pos_of_le {a c : ℕ} (h : c ≤ a) : 0 < a.descFactorial c := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_pos (Nat.factorial_pos c) (Nat.choose_pos h)

lemma descFactorial_cast_real (a c : ℕ) (h : c ≤ a) :
    (a.descFactorial c : ℝ) = ∏ ℓ ∈ range c, ((a : ℝ) - (ℓ : ℝ)) := by
  rw [← prod_sub_eq_descFactorial, Nat.cast_prod]
  refine prod_congr rfl fun ℓ hℓ => ?_
  rw [mem_range] at hℓ
  exact Nat.cast_sub (by omega)

/-- Exact real ratios (5.1) dividing by `C(n - c, d)`. -/
lemma choose_ratios_real {n c d : ℕ} (h : d + c ≤ n) :
    let M := max (d + c) (n - d)
    let m := min (d + c) (n - d)
    (Nat.choose n (d + c) : ℝ) / (Nat.choose (n - c) d : ℝ) =
      ∏ ℓ ∈ range c, ((n : ℝ) - ℓ) / ((d + c : ℕ) - (ℓ : ℝ)) ∧
    (Nat.choose n d : ℝ) / (Nat.choose (n - c) d : ℝ) =
      ∏ ℓ ∈ range c, ((n : ℝ) - ℓ) / ((n - d : ℕ) - (ℓ : ℝ)) ∧
    (min (Nat.choose n d) (Nat.choose n (d + c)) : ℝ) / (Nat.choose (n - c) d : ℝ) =
      ∏ ℓ ∈ range c, ((n : ℝ) - ℓ) / ((M : ℕ) - (ℓ : ℝ)) ∧
    Real.sqrt ((Nat.choose n (d + c) : ℝ) * (Nat.choose n d : ℝ)) /
        (Nat.choose (n - c) d : ℝ) =
      ∏ ℓ ∈ range c, ((n : ℝ) - ℓ) /
        Real.sqrt ((((M : ℕ) : ℝ) - ℓ) * (((m : ℕ) : ℝ) - ℓ)) := by
  have hb_pos : (0 : ℝ) < (Nat.choose (n - c) d : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d ≤ n - c)
  have hp_pos : (0 : ℝ) < ((d + c).descFactorial c : ℝ) := by
    exact_mod_cast descFactorial_pos_of_le (by omega : c ≤ d + c)
  have hd_pos : (0 : ℝ) < ((n - d).descFactorial c : ℝ) := by
    exact_mod_cast descFactorial_pos_of_le (by omega : c ≤ n - d)
  have h1 : (Nat.choose n (d + c) : ℝ) / (Nat.choose (n - c) d : ℝ) =
      ∏ ℓ ∈ range c, ((n : ℝ) - ℓ) / ((d + c : ℕ) - (ℓ : ℝ)) := by
    rw [prod_div_distrib, ← descFactorial_cast_real n c (by omega),
      ← descFactorial_cast_real (d + c) c (by omega), div_eq_div_iff hb_pos.ne' hp_pos.ne']
    exact_mod_cast (choose_ratio_primal_nat h).trans (mul_comm _ _)
  have h2 : (Nat.choose n d : ℝ) / (Nat.choose (n - c) d : ℝ) =
      ∏ ℓ ∈ range c, ((n : ℝ) - ℓ) / ((n - d : ℕ) - (ℓ : ℝ)) := by
    rw [prod_div_distrib, ← descFactorial_cast_real n c (by omega),
      ← descFactorial_cast_real (n - d) c (by omega), div_eq_div_iff hb_pos.ne' hd_pos.ne']
    exact_mod_cast (choose_ratio_dual_nat h).trans (mul_comm _ _)
  have h3 : (min (Nat.choose n d) (Nat.choose n (d + c)) : ℝ) / (Nat.choose (n - c) d : ℝ) =
      ∏ ℓ ∈ range c, ((n : ℝ) - ℓ) / ((max (d + c) (n - d) : ℕ) - (ℓ : ℝ)) := by
    have hmin_div : ∀ x y : ℝ, min x y / (Nat.choose (n - c) d : ℝ) =
        min (x / (Nat.choose (n - c) d : ℝ)) (y / (Nat.choose (n - c) d : ℝ)) := fun x y => by
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy, min_eq_left (div_le_div_of_nonneg_right hxy hb_pos.le)]
      · rw [min_eq_right hyx, min_eq_right (div_le_div_of_nonneg_right hyx hb_pos.le)]
    rw [hmin_div, h2, h1]
    rcases le_total (d + c) (n - d) with hle | hle
    · rw [max_eq_right hle, min_eq_left]
      refine prod_le_prod (fun ℓ hℓ => ?_) (fun ℓ hℓ => ?_)
      · rw [mem_range] at hℓ; apply div_nonneg <;> [exact sub_nonneg.mpr (by exact_mod_cast (by omega : ℓ ≤ n));
          exact sub_nonneg.mpr (by exact_mod_cast (by omega : ℓ ≤ n - d))]
      · rw [mem_range] at hℓ
        apply div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast (by omega : ℓ ≤ n)))
        · exact sub_pos.mpr (by exact_mod_cast (by omega : ℓ < d + c))
        · have : ((d + c : ℕ) : ℝ) ≤ ((n - d : ℕ) : ℝ) := by exact_mod_cast hle
          linarith
    · rw [max_eq_left hle, min_eq_right]
      refine prod_le_prod (fun ℓ hℓ => ?_) (fun ℓ hℓ => ?_)
      · rw [mem_range] at hℓ; apply div_nonneg <;> [exact sub_nonneg.mpr (by exact_mod_cast (by omega : ℓ ≤ n));
          exact sub_nonneg.mpr (by exact_mod_cast (by omega : ℓ ≤ d + c))]
      · rw [mem_range] at hℓ
        apply div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast (by omega : ℓ ≤ n)))
        · exact sub_pos.mpr (by exact_mod_cast (by omega : ℓ < n - d))
        · have : ((n - d : ℕ) : ℝ) ≤ ((d + c : ℕ) : ℝ) := by exact_mod_cast hle
          linarith
  have h4 : Real.sqrt ((Nat.choose n (d + c) : ℝ) * (Nat.choose n d : ℝ)) /
        (Nat.choose (n - c) d : ℝ) =
      ∏ ℓ ∈ range c, ((n : ℝ) - ℓ) /
        Real.sqrt ((((max (d + c) (n - d) : ℕ) : ℝ) - ℓ) * (((min (d + c) (n - d) : ℕ) : ℝ) - ℓ)) := by
    have hlhs : Real.sqrt ((Nat.choose n (d + c) : ℝ) * (Nat.choose n d : ℝ)) /
        (Nat.choose (n - c) d : ℝ) =
        Real.sqrt (((Nat.choose n (d + c) : ℝ) / (Nat.choose (n - c) d : ℝ)) *
          ((Nat.choose n d : ℝ) / (Nat.choose (n - c) d : ℝ))) := by
      rw [div_mul_div_comm, ← sq, Real.sqrt_div (by positivity), Real.sqrt_sq hb_pos.le]
    rw [hlhs, h1, h2, ← prod_mul_distrib, Real.sqrt_prod]
    · refine prod_congr rfl fun ℓ hℓ => ?_
      rw [mem_range] at hℓ
      have hnℓ : 0 ≤ (n : ℝ) - ℓ := sub_nonneg.mpr (by exact_mod_cast (by omega : ℓ ≤ n))
      rw [div_mul_div_comm, ← sq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hnℓ]
      congr 2
      rcases le_total (d + c) (n - d) with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]; ring
      · rw [max_eq_left hle, min_eq_right hle]
    · intro ℓ hℓ
      rw [mem_range] at hℓ
      apply mul_nonneg <;> apply div_nonneg
      · exact sub_nonneg.mpr (by exact_mod_cast (by omega : ℓ ≤ n))
      · exact sub_nonneg.mpr (by exact_mod_cast (by omega : ℓ ≤ d + c))
      · exact sub_nonneg.mpr (by exact_mod_cast (by omega : ℓ ≤ n))
      · exact sub_nonneg.mpr (by exact_mod_cast (by omega : ℓ ≤ n - d))
  exact ⟨h1, h2, h3, h4⟩

/-! ## Section 2: Lemma 5.1 (Contraction-graph cut bound) -/

/-- Data defining a Kronecker--Koszul contraction diagram on `(ℂ^n)^{⊗ 3}` of degree `k`. -/
structure KKData (n k : ℕ) where
  s : Fin 3 → ℕ
  part : (i : Fin 3) → Fin k → Fin (s i)
  nonempty : ∀ (i : Fin 3) (j : Fin (s i)), (univ.filter fun t => part i t = j).Nonempty
  d' : (i : Fin 3) → Fin (s i) → ℕ
  deg_le : ∀ (i : Fin 3) (j : Fin (s i)), d' i j + (univ.filter fun t => part i t = j).card ≤ n

namespace KKData

variable {n k : ℕ} (D : KKData n k)

abbrev Block := Σ i : Fin 3, Fin (D.s i)

def blockSet (b : D.Block) : Finset (Fin k) :=
  univ.filter fun t => D.part b.1 t = b.2

def c (b : D.Block) : ℕ := (D.blockSet b).card

lemma c_pos (b : D.Block) : 1 ≤ D.c b := Finset.card_pos.mpr (D.nonempty b.1 b.2)

lemma sum_c_mode (i : Fin 3) : ∑ j : Fin (D.s i), D.c ⟨i, j⟩ = k := by
  simpa [c, blockSet] using
    (Finset.card_eq_sum_card_fiberwise (f := D.part i) (s := (univ : Finset (Fin k)))
      (t := (univ : Finset (Fin (D.s i)))) (fun _ _ => by simp)).symm

lemma sum_c_total : ∑ b : D.Block, D.c b = 3 * k := by
  rw [Fintype.sum_sigma]
  simp only [sum_c_mode, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- The binomial denominator `B = ∏_{i,j} C(n - c_{i,j}, d'_{i,j})`. -/
def denom : ℕ := ∏ b : D.Block, Nat.choose (n - D.c b) (D.d' b.1 b.2)

lemma denom_pos : 0 < D.denom :=
  Finset.prod_pos fun b _ => Nat.choose_pos (by have := D.deg_le b.1 b.2; simp only [c, blockSet]; omega)

/-- Exterior basis sets for `F^+_{i,j}` and `F^-_{i,j}` (`true` = `+`, `false` = `-`). -/
abbrev FPlus (b : D.Block) := {S : Finset (Fin n) // S.card = D.d' b.1 b.2 + D.c b}
abbrev FMinus (b : D.Block) := {S : Finset (Fin n) // S.card = D.d' b.1 b.2}
abbrev Edge := D.Block × Bool

def EdgeSpace (e : D.Edge) : Type :=
  if e.2 then D.FPlus e.1 else D.FMinus e.1

noncomputable instance instFintypeEdgeSpace (e : D.Edge) : Fintype (D.EdgeSpace e) := by
  unfold EdgeSpace; split_ifs <;> exact inferInstance

noncomputable instance instDecEqEdgeSpace (e : D.Edge) : DecidableEq (D.EdgeSpace e) := by
  unfold EdgeSpace; split_ifs <;> exact inferInstance

/-- Exact exterior-product tensor encoding `J_{i,j}` in equation (2.3). -/
noncomputable def wedgeBlock (b : D.Block) (sPlus : D.FPlus b) (sMinus : D.FMinus b)
    (v : {t : Fin k // t ∈ D.blockSet b} → Fin n) : ℂ :=
  if Function.Injective v ∧ Disjoint (univ.image v) sMinus.1 ∧
      univ.image v ∪ sMinus.1 = sPlus.1 then
    let invV := (univ.filter fun p : {t // t ∈ D.blockSet b} × {t // t ∈ D.blockSet b} =>
      p.1.1 < p.2.1 ∧ v p.2 < v p.1).card
    let invCross := (univ.filter fun p : {t // t ∈ D.blockSet b} × Fin n =>
      p.2 ∈ sMinus.1 ∧ p.2 < v p.1).card
    (-1 : ℂ) ^ (invV + invCross)
  else 0

/-- General bipartite contraction tensor `T_π` of equation (2.3) (with arbitrary block tensors `J`). -/
noncomputable def contractTensor (T : Fin n → Fin n → Fin n → ℂ)
    (J : ∀ b : D.Block, D.FPlus b → D.FMinus b → ({t // t ∈ D.blockSet b} → Fin n) → ℂ)
    (w : (e : D.Edge) → D.EdgeSpace e) : ℂ :=
  ∑ v : Fin 3 × Fin k → Fin n,
    (∏ t : Fin k, T (v (0, t)) (v (1, t)) (v (2, t))) *
    (∏ b : D.Block, J b (w (b, true)) (w (b, false)) (fun t => v (b.1, t.1)))

/-- Classical flattening `Φ_{W_1, W_2}(T_π)` induced by a bipartition `side : Edge → Bool`. -/
noncomputable def flattening (side : D.Edge → Bool) (T : Fin n → Fin n → Fin n → ℂ)
    (J : ∀ b : D.Block, D.FPlus b → D.FMinus b → ({t // t ∈ D.blockSet b} → Fin n) → ℂ) :
    Matrix ((e : {e : D.Edge // side e = true}) → D.EdgeSpace e.1)
           ((e : {e : D.Edge // side e = false}) → D.EdgeSpace e.1) ℂ :=
  fun w2 w1 =>
    D.contractTensor T J fun e =>
      if h : side e = true then w2 ⟨e, h⟩
      else w1 ⟨e, Bool.eq_false_iff.mpr h⟩

/-- Helper: cardinality of `{S : Finset (Fin n) // S.card = m}` equals `C(n, m)`. -/
lemma card_subtype_card (m : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card = m} = Nat.choose n m := by
  have heq : ({S : Finset (Fin n) // S.card = m}) ≃
      (Finset.powersetCard m (univ : Finset (Fin n))) :=
    { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma prod_subtype_eq_filter {α β : Type*} [Fintype α] [CommMonoid β]
    (p : α → Prop) [DecidablePred p] [Fintype {a // p a}] (f : α → β) :
    ∏ x : {a // p a}, f x.1 = ∏ a ∈ univ.filter p, f a := by
  rw [← Finset.prod_subtype (univ.filter p) (fun _ => by simp) f]

/-- Helper: product of `dim W_1` and `dim W_2` equals `∏ C(n, d'+c) C(n, d')`. -/
lemma card_W1_mul_W2 (side : D.Edge → Bool) :
    Fintype.card ((e : {e : D.Edge // side e = false}) → D.EdgeSpace e.1) *
    Fintype.card ((e : {e : D.Edge // side e = true}) → D.EdgeSpace e.1) =
    ∏ b : D.Block, Nat.choose n (D.d' b.1 b.2 + D.c b) * Nat.choose n (D.d' b.1 b.2) := by
  simp only [Fintype.card_pi]
  have hsplit : (∏ e : {e : D.Edge // side e = false}, Fintype.card (D.EdgeSpace e.1)) *
      (∏ e : {e : D.Edge // side e = true}, Fintype.card (D.EdgeSpace e.1)) =
      ∏ e : D.Edge, Fintype.card (D.EdgeSpace e) := by
    rw [prod_subtype_eq_filter (fun e : D.Edge => side e = false) (fun e => Fintype.card (D.EdgeSpace e)),
      prod_subtype_eq_filter (fun e : D.Edge => side e = true) (fun e => Fintype.card (D.EdgeSpace e))]
    have hcomp : (univ.filter fun e : D.Edge => side e = true) =
        (univ.filter fun e : D.Edge => side e = false)ᶜ := by
      ext e; cases side e <;> simp
    rw [hcomp, Finset.prod_mul_prod_compl]
  rw [hsplit, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Fintype.prod_bool]
  simp only [EdgeSpace, ↓reduceIte, Bool.false_eq_true, card_subtype_card]

/-- Ambient geometric-mean rank bound (5.2). -/
theorem ambient_rank_bound (side : D.Edge → Bool) (T : Fin n → Fin n → Fin n → ℂ)
    (J : ∀ b : D.Block, D.FPlus b → D.FMinus b → ({t // t ∈ D.blockSet b} → Fin n) → ℂ) :
    ((D.flattening side T J).rank : ℝ) / (D.denom : ℝ) ≤
      ∏ b : D.Block, ∏ ℓ ∈ range (D.c b),
        ((n : ℝ) - ℓ) /
          Real.sqrt ((((max (D.d' b.1 b.2 + D.c b) (n - D.d' b.1 b.2) : ℕ) : ℝ) - ℓ) *
                     (((min (D.d' b.1 b.2 + D.c b) (n - D.d' b.1 b.2) : ℕ) : ℝ) - ℓ)) := by
  have hb_pos : (0 : ℝ) < (D.denom : ℝ) := by exact_mod_cast D.denom_pos
  have hr2 : (D.flattening side T J).rank ≤
      Fintype.card ((e : {e : D.Edge // side e = true}) → D.EdgeSpace e.1) :=
    Matrix.rank_le_card_height _
  have hr1 : (D.flattening side T J).rank ≤
      Fintype.card ((e : {e : D.Edge // side e = false}) → D.EdgeSpace e.1) :=
    Matrix.rank_le_card_width _
  have hsq : ((D.flattening side T J).rank : ℝ) ^ 2 ≤
      ((∏ b : D.Block, Nat.choose n (D.d' b.1 b.2 + D.c b) * Nat.choose n (D.d' b.1 b.2) : ℕ) : ℝ) := by
    rw [← D.card_W1_mul_W2 side, Nat.cast_mul, sq]
    exact mul_le_mul (by exact_mod_cast hr1) (by exact_mod_cast hr2) (by positivity) (by positivity)
  have hr_le : ((D.flattening side T J).rank : ℝ) ≤
      Real.sqrt (∏ b : D.Block, (Nat.choose n (D.d' b.1 b.2 + D.c b) : ℝ) *
        (Nat.choose n (D.d' b.1 b.2) : ℝ)) := by
    have := Real.le_sqrt_of_sq_le hsq
    simpa [Nat.cast_prod, Nat.cast_mul] using this
  calc ((D.flattening side T J).rank : ℝ) / (D.denom : ℝ)
      ≤ Real.sqrt (∏ b : D.Block, (Nat.choose n (D.d' b.1 b.2 + D.c b) : ℝ) *
          (Nat.choose n (D.d' b.1 b.2) : ℝ)) / (D.denom : ℝ) :=
        div_le_div_of_nonneg_right hr_le hb_pos.le
    _ = ∏ b : D.Block, Real.sqrt ((Nat.choose n (D.d' b.1 b.2 + D.c b) : ℝ) *
          (Nat.choose n (D.d' b.1 b.2) : ℝ)) / (Nat.choose (n - D.c b) (D.d' b.1 b.2) : ℝ) := by
        rw [Real.sqrt_prod univ (fun _ _ => by positivity), denom, Nat.cast_prod, prod_div_distrib]
    _ = _ := by
        refine prod_congr rfl fun b _ => (choose_ratios_real (D.deg_le b.1 b.2)).2.2.2

/-- Majority vote on three booleans: at most one input disagrees with the output. -/
private def maj3 (a b c : Bool) : Bool :=
  (a && b) || (b && c) || (a && c)

private lemma maj3_disagree_le_one (a b c : Bool) :
    (if a != maj3 a b c then 1 else 0) +
    (if b != maj3 a b c then 1 else 0) +
    (if c != maj3 a b c then 1 else 0) ≤ 1 := by
  cases a <;> cases b <;> cases c <;> decide

/-- Lemma 5.1: explicit contraction-graph cut rank bound (equation (5.3)). -/
theorem lemma_mincut (side : D.Edge → Bool) (T : Fin n → Fin n → Fin n → ℂ)
    (J : ∀ b : D.Block, D.FPlus b → D.FMinus b → ({t // t ∈ D.blockSet b} → Fin n) → ℂ) :
    ((D.flattening side T J).rank : ℝ) / (D.denom : ℝ) ≤
      (n : ℝ) ^ k * ∏ b : D.Block, ∏ ℓ ∈ range (D.c b),
        ((n : ℝ) - ℓ) / ((max (D.d' b.1 b.2 + D.c b) (n - D.d' b.1 b.2) : ℕ) - (ℓ : ℝ)) := by
  classical
  -- Step 1: assign each block vertex `b` to the side of its larger open edge.
  let bSide : D.Block → Bool := fun b =>
    if side (b, true) = side (b, false) then side (b, true)
    else if Nat.choose n (D.d' b.1 b.2 + D.c b) ≥ Nat.choose n (D.d' b.1 b.2) then side (b, true)
    else side (b, false)
  -- Step 2: assign each degree-3 tensor vertex `t` to the majority side of its 3 neighbors.
  let tSide : Fin k → Bool := fun t =>
    maj3 (bSide ⟨0, D.part 0 t⟩) (bSide ⟨1, D.part 1 t⟩) (bSide ⟨2, D.part 2 t⟩)
  -- Classify crossing open edges and internal edges.
  let C0 := {e : D.Edge // side e = false ∧ bSide e.1 = true}
  let C1 := {e : D.Edge // side e = true ∧ bSide e.1 = false}
  let Int0 := {p : Fin 3 × Fin k // tSide p.2 = false ∧ bSide ⟨p.1, D.part p.1 p.2⟩ = false}
  let Int1 := {p : Fin 3 × Fin k // tSide p.2 = true ∧ bSide ⟨p.1, D.part p.1 p.2⟩ = true}
  let IntC := {p : Fin 3 × Fin k // bSide ⟨p.1, D.part p.1 p.2⟩ ≠ tSide p.2}
  let W1 := (e : {e : D.Edge // side e = false}) → D.EdgeSpace e.1
  let W2 := (e : {e : D.Edge // side e = true}) → D.EdgeSpace e.1
  let Cut := ((e : C0) → D.EdgeSpace e.1) × ((e : C1) → D.EdgeSpace e.1) × (IntC → Fin n)
  -- Reconstruct the edge assignment visible on Side 1 (`bSide e.1 = false`).
  let wLeft (w1 : W1) (c1 : (e : C1) → D.EdgeSpace e.1) (e : D.Edge) (hb : bSide e.1 = false) :
      D.EdgeSpace e :=
    if hs : side e = false then w1 ⟨e, hs⟩
    else c1 ⟨e, ⟨Bool.eq_true_of_not_eq_false hs, hb⟩⟩
  -- Reconstruct the edge assignment visible on Side 2 (`bSide e.1 = true`).
  let wRight (w2 : W2) (c0 : (e : C0) → D.EdgeSpace e.1) (e : D.Edge) (hb : bSide e.1 = true) :
      D.EdgeSpace e :=
    if hs : side e = true then w2 ⟨e, hs⟩
    else c0 ⟨e, ⟨Bool.eq_false_iff.mpr hs, hb⟩⟩
  -- Glue internal edge assignments.
  let vLeft (v0 : Int0 → Fin n) (vC : IntC → Fin n) (p : Fin 3 × Fin k) : Fin n :=
    if h : tSide p.2 = false ∧ bSide ⟨p.1, D.part p.1 p.2⟩ = false then v0 ⟨p, h⟩
    else if hc : bSide ⟨p.1, D.part p.1 p.2⟩ ≠ tSide p.2 then vC ⟨p, hc⟩
    else if h0 : 0 < n then ⟨0, h0⟩ else Fin.elim0 (by have := D.deg_le 0 (D.part 0 p.2); have := D.c_pos ⟨0, D.part 0 p.2⟩; simp only [c, blockSet] at this; omega)
  let vRight (v1 : Int1 → Fin n) (vC : IntC → Fin n) (p : Fin 3 × Fin k) : Fin n :=
    if h : tSide p.2 = true ∧ bSide ⟨p.1, D.part p.1 p.2⟩ = true then v1 ⟨p, h⟩
    else if hc : bSide ⟨p.1, D.part p.1 p.2⟩ ≠ tSide p.2 then vC ⟨p, hc⟩
    else if h0 : 0 < n then ⟨0, h0⟩ else Fin.elim0 (by have := D.deg_le 0 (D.part 0 p.2); have := D.c_pos ⟨0, D.part 0 p.2⟩; simp only [c, blockSet] at this; omega)
  let L1 : Matrix Cut W1 ℂ := fun cut w1 =>
    if cut.1 = (fun e : C0 => w1 ⟨e.1, e.2.1⟩) then
      ∑ v0 : Int0 → Fin n,
        (∏ t : {t : Fin k // tSide t = false},
          T (vLeft v0 cut.2.2 (0, t.1)) (vLeft v0 cut.2.2 (1, t.1)) (vLeft v0 cut.2.2 (2, t.1))) *
        (∏ b : {b : D.Block // bSide b = false},
          J b.1 (wLeft w1 cut.2.1 (b.1, true) b.2) (wLeft w1 cut.2.1 (b.1, false) b.2)
            (fun t => vLeft v0 cut.2.2 (b.1.1, t.1)))
    else 0
  let L2 : Matrix W2 Cut ℂ := fun w2 cut =>
    if cut.2.1 = (fun e : C1 => w2 ⟨e.1, e.2.1⟩) then
      ∑ v1 : Int1 → Fin n,
        (∏ t : {t : Fin k // tSide t = true},
          T (vRight v1 cut.2.2 (0, t.1)) (vRight v1 cut.2.2 (1, t.1)) (vRight v1 cut.2.2 (2, t.1))) *
        (∏ b : {b : D.Block // bSide b = true},
          J b.1 (wRight w2 cut.1 (b.1, true) b.2) (wRight w2 cut.1 (b.1, false) b.2)
            (fun t => vRight v1 cut.2.2 (b.1.1, t.1)))
    else 0
  -- Equivalence splitting `Fin 3 × Fin k → Fin n` into `(IntC → Fin n) × (Int1 → Fin n) × (Int0 → Fin n)`.
  let vEquiv : (Fin 3 × Fin k → Fin n) ≃ (IntC → Fin n) × (Int1 → Fin n) × (Int0 → Fin n) :=
    { toFun := fun v => (fun p => v p.1, fun p => v p.1, fun p => v p.1)
      invFun := fun ⟨vC, v1, v0⟩ p =>
        if h0 : tSide p.2 = false ∧ bSide ⟨p.1, D.part p.1 p.2⟩ = false then v0 ⟨p, h0⟩
        else if h1 : tSide p.2 = true ∧ bSide ⟨p.1, D.part p.1 p.2⟩ = true then v1 ⟨p, h1⟩
        else vC ⟨p, by
          cases ht : tSide p.2 <;> cases hb : bSide ⟨p.1, D.part p.1 p.2⟩ <;> simp_all⟩
      left_inv := fun v => by funext p; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨vC, v1, v0⟩ => by
        ext p <;> dsimp only
        · have hc := p.2
          split_ifs with h0 h1
          · exact absurd (h0.2.trans h0.1.symm) hc
          · exact absurd (h1.2.trans h1.1.symm) hc
          · rfl
        · have h1 := p.2; split_ifs <;> simp_all
        · have h0 := p.2; split_ifs <;> simp_all }
  have hfac : D.flattening side T J = L2 * L1 := by
    ext w2 w1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hvL_eq : ∀ (vC : IntC → Fin n) (v1 : Int1 → Fin n) (v0 : Int0 → Fin n) (p : Fin 3 × Fin k),
        tSide p.2 = false ∨ bSide ⟨p.1, D.part p.1 p.2⟩ = false →
        vEquiv.symm (vC, v1, v0) p = vLeft v0 vC p := by
      intro vC v1 v0 p hp
      simp only [vEquiv, Equiv.coe_fn_symm_mk, vLeft]
      by_cases ht : tSide p.2 = false <;> by_cases hb : bSide ⟨p.1, D.part p.1 p.2⟩ = false
      · rw [dif_pos ⟨ht, hb⟩, dif_pos ⟨ht, hb⟩]
      · have hbt : bSide ⟨p.1, D.part p.1 p.2⟩ = true := Bool.eq_true_of_not_eq_false hb
        have hne : bSide ⟨p.1, D.part p.1 p.2⟩ ≠ tSide p.2 := by rw [ht, hbt]; decide
        rw [dif_neg (fun h' => hb h'.2), dif_neg (fun h' => by rw [ht] at h'; cases h'.1),
          dif_neg (fun h' => hb h'.2), dif_pos hne]
      · have htt : tSide p.2 = true := Bool.eq_true_of_not_eq_false ht
        have hne : bSide ⟨p.1, D.part p.1 p.2⟩ ≠ tSide p.2 := by rw [htt, hb]; decide
        rw [dif_neg (fun h' => ht h'.1), dif_neg (fun h' => by rw [hb] at h'; cases h'.2),
          dif_neg (fun h' => ht h'.1), dif_pos hne]
      · exfalso; rcases hp with h | h <;> [exact ht h; exact hb h]
    have hvR_eq : ∀ (vC : IntC → Fin n) (v1 : Int1 → Fin n) (v0 : Int0 → Fin n) (p : Fin 3 × Fin k),
        tSide p.2 = true ∨ bSide ⟨p.1, D.part p.1 p.2⟩ = true →
        vEquiv.symm (vC, v1, v0) p = vRight v1 vC p := by
      intro vC v1 v0 p hp
      simp only [vEquiv, Equiv.coe_fn_symm_mk, vRight]
      by_cases ht : tSide p.2 = true <;> by_cases hb : bSide ⟨p.1, D.part p.1 p.2⟩ = true
      · have hnf : ¬ (tSide p.2 = false ∧ bSide ⟨p.1, D.part p.1 p.2⟩ = false) := fun h' => by simp [ht] at h'
        rw [dif_neg hnf, dif_pos ⟨ht, hb⟩, dif_pos ⟨ht, hb⟩]
      · have hbf : bSide ⟨p.1, D.part p.1 p.2⟩ = false := Bool.eq_false_iff.mpr hb
        have hne : bSide ⟨p.1, D.part p.1 p.2⟩ ≠ tSide p.2 := by rw [ht, hbf]; decide
        have hnf : ¬ (tSide p.2 = false ∧ bSide ⟨p.1, D.part p.1 p.2⟩ = false) := fun h' => by simp [ht] at h'
        rw [dif_neg hnf, dif_neg (fun h' => hb h'.2), dif_neg (fun h' => hb h'.2), dif_pos hne]
      · have htf : tSide p.2 = false := Bool.eq_false_iff.mpr ht
        have hne : bSide ⟨p.1, D.part p.1 p.2⟩ ≠ tSide p.2 := by rw [htf, hb]; decide
        have hnf : ¬ (tSide p.2 = false ∧ bSide ⟨p.1, D.part p.1 p.2⟩ = false) := fun h' => by simp [hb] at h'
        rw [dif_neg hnf, dif_neg (fun h' => ht h'.1), dif_neg (fun h' => ht h'.1), dif_pos hne]
      · exfalso; rcases hp with h | h <;> [exact ht h; exact hb h]
    have hwR_eq : ∀ (b : {b // bSide b = true}) (fl : Bool),
        (if h : side (b.1, fl) = true then w2 ⟨(b.1, fl), h⟩ else w1 ⟨(b.1, fl), Bool.eq_false_iff.mpr h⟩) =
        wRight w2 (fun e => w1 ⟨e.1, e.2.1⟩) (b.1, fl) b.2 := by
      intro b fl
      by_cases hs : side (b.1, fl) = true <;> simp [wRight, hs]
    have hwL_eq : ∀ (b : {b // bSide b = false}) (fl : Bool),
        (if h : side (b.1, fl) = true then w2 ⟨(b.1, fl), h⟩ else w1 ⟨(b.1, fl), Bool.eq_false_iff.mpr h⟩) =
        wLeft w1 (fun e => w2 ⟨e.1, e.2.1⟩) (b.1, fl) b.2 := by
      intro b fl
      by_cases hs : side (b.1, fl) = false
      · have hnt : side (b.1, fl) ≠ true := by simp [hs]
        simp [wLeft, hs, hnt]
      · have htr : side (b.1, fl) = true := Bool.eq_true_of_not_eq_false hs
        simp [wLeft, hs, htr]
    have hsum_c0 : ∀ (c0 : (e : C0) → D.EdgeSpace e.1),
        (∑ x : ((e : C1) → D.EdgeSpace e.1) × (IntC → Fin n), L2 w2 (c0, x) * L1 (c0, x) w1) =
        if c0 = fun e : C0 => w1 ⟨e.1, e.2.1⟩ then
          ∑ vC : IntC → Fin n,
            (∑ v1 : Int1 → Fin n,
              (∏ t : {t // tSide t = true}, T (vRight v1 vC (0, t.1)) (vRight v1 vC (1, t.1)) (vRight v1 vC (2, t.1))) *
              (∏ b : {b // bSide b = true}, J b.1 (wRight w2 c0 (b.1, true) b.2) (wRight w2 c0 (b.1, false) b.2)
                (fun t => vRight v1 vC (b.1.1, t.1)))) *
            (∑ v0 : Int0 → Fin n,
              (∏ t : {t // tSide t = false}, T (vLeft v0 vC (0, t.1)) (vLeft v0 vC (1, t.1)) (vLeft v0 vC (2, t.1))) *
              (∏ b : {b // bSide b = false}, J b.1 (wLeft w1 (fun e : C1 => w2 ⟨e.1, e.2.1⟩) (b.1, true) b.2)
                (wLeft w1 (fun e : C1 => w2 ⟨e.1, e.2.1⟩) (b.1, false) b.2) (fun t => vLeft v0 vC (b.1.1, t.1))))
        else 0 := by
      intro c0
      rw [Fintype.sum_prod_type]
      simp only [L2, L1]
      split_ifs with hc0
      · simp only [hc0, ↓reduceIte, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun vC _ => ?_
        rw [Finset.sum_eq_single (fun e : C1 => w2 ⟨e.1, e.2.1⟩)
          (fun c1 _ hc1 => if_neg hc1) (fun h => absurd (mem_univ _) h), if_pos rfl]
      · simp only [if_neg hc0, mul_zero, ite_self, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun c0 _ => hsum_c0 c0]
    rw [Finset.sum_eq_single (fun e : C0 => w1 ⟨e.1, e.2.1⟩)
      (fun c0 _ hc0 => if_neg hc0) (fun h => absurd (mem_univ _) h), if_pos rfl]
    simp only [flattening, contractTensor]
    rw [← Fintype.sum_equiv vEquiv.symm _ _ (fun _ => rfl)]
    have hsplit : ∀ (v : Fin 3 × Fin k → Fin n),
        (∏ t : Fin k, T (v (0, t)) (v (1, t)) (v (2, t))) *
        (∏ b : D.Block, J b
          (if h : side (b, true) = true then w2 ⟨(b, true), h⟩ else w1 ⟨(b, true), Bool.eq_false_iff.mpr h⟩)
          (if h : side (b, false) = true then w2 ⟨(b, false), h⟩ else w1 ⟨(b, false), Bool.eq_false_iff.mpr h⟩)
          (fun t => v (b.1, t.1))) =
        ((∏ t : {t // tSide t = true}, T (v (0, t.1)) (v (1, t.1)) (v (2, t.1))) *
         (∏ b : {b // bSide b = true}, J b.1
            (wRight w2 (fun e => w1 ⟨e.1, e.2.1⟩) (b.1, true) b.2)
            (wRight w2 (fun e => w1 ⟨e.1, e.2.1⟩) (b.1, false) b.2)
            (fun t => v (b.1.1, t.1)))) *
        ((∏ t : {t // tSide t = false}, T (v (0, t.1)) (v (1, t.1)) (v (2, t.1))) *
         (∏ b : {b // bSide b = false}, J b.1
            (wLeft w1 (fun e => w2 ⟨e.1, e.2.1⟩) (b.1, true) b.2)
            (wLeft w1 (fun e => w2 ⟨e.1, e.2.1⟩) (b.1, false) b.2)
            (fun t => v (b.1.1, t.1)))) := by
      intro v
      have hT_split : (∏ t : Fin k, T (v (0, t)) (v (1, t)) (v (2, t))) =
          (∏ t : {t // tSide t = true}, T (v (0, t.1)) (v (1, t.1)) (v (2, t.1))) *
          (∏ t : {t // tSide t = false}, T (v (0, t.1)) (v (1, t.1)) (v (2, t.1))) := by
        rw [prod_subtype_eq_filter (fun t => tSide t = true) (fun t => T (v (0, t)) (v (1, t)) (v (2, t))),
          prod_subtype_eq_filter (fun t => tSide t = false) (fun t => T (v (0, t)) (v (1, t)) (v (2, t)))]
        have hc : (univ.filter fun t => tSide t = false) = (univ.filter fun t => tSide t = true)ᶜ := by
          ext t; cases tSide t <;> simp
        rw [hc, Finset.prod_mul_prod_compl]
      have hJ_split : ∀ (g : D.Block → ℂ), (∏ b : D.Block, g b) =
          (∏ b : {b // bSide b = true}, g b.1) * (∏ b : {b // bSide b = false}, g b.1) := by
        intro g
        rw [prod_subtype_eq_filter (fun b => bSide b = true),
          prod_subtype_eq_filter (fun b => bSide b = false)]
        have hc : (univ.filter fun b => bSide b = false) = (univ.filter fun b => bSide b = true)ᶜ := by
          ext b; cases bSide b <;> simp
        rw [hc, Finset.prod_mul_prod_compl]
      rw [hT_split, hJ_split]
      have hJR : (∏ b : {b // bSide b = true}, J b.1
            (if h : side (b.1, true) = true then w2 ⟨(b.1, true), h⟩ else w1 ⟨(b.1, true), Bool.eq_false_iff.mpr h⟩)
            (if h : side (b.1, false) = true then w2 ⟨(b.1, false), h⟩ else w1 ⟨(b.1, false), Bool.eq_false_iff.mpr h⟩)
            (fun t => v (b.1.1, t.1))) =
          ∏ b : {b // bSide b = true}, J b.1
            (wRight w2 (fun e => w1 ⟨e.1, e.2.1⟩) (b.1, true) b.2)
            (wRight w2 (fun e => w1 ⟨e.1, e.2.1⟩) (b.1, false) b.2)
            (fun t => v (b.1.1, t.1)) :=
        Finset.prod_congr rfl fun b _ => by rw [hwR_eq b true, hwR_eq b false]
      have hJL : (∏ b : {b // bSide b = false}, J b.1
            (if h : side (b.1, true) = true then w2 ⟨(b.1, true), h⟩ else w1 ⟨(b.1, true), Bool.eq_false_iff.mpr h⟩)
            (if h : side (b.1, false) = true then w2 ⟨(b.1, false), h⟩ else w1 ⟨(b.1, false), Bool.eq_false_iff.mpr h⟩)
            (fun t => v (b.1.1, t.1))) =
          ∏ b : {b // bSide b = false}, J b.1
            (wLeft w1 (fun e => w2 ⟨e.1, e.2.1⟩) (b.1, true) b.2)
            (wLeft w1 (fun e => w2 ⟨e.1, e.2.1⟩) (b.1, false) b.2)
            (fun t => v (b.1.1, t.1)) :=
        Finset.prod_congr rfl fun b _ => by rw [hwL_eq b true, hwL_eq b false]
      rw [hJR, hJL]; ring
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun vC _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v0 _ => ?_
    dsimp only
    rw [hsplit (vEquiv.symm (vC, v1, v0))]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        rw [hvR_eq vC v1 v0 _ (Or.inl t.2), hvR_eq vC v1 v0 _ (Or.inl t.2), hvR_eq vC v1 v0 _ (Or.inl t.2)]
      · refine Finset.prod_congr rfl fun b _ => ?_
        congr 1; funext t
        have hpt : D.part b.1.1 t.1 = b.1.2 := (Finset.mem_filter.mp t.2).2
        exact hvR_eq vC v1 v0 _ (Or.inr (by simpa [hpt] using b.2))
    · congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        rw [hvL_eq vC v1 v0 _ (Or.inl t.2), hvL_eq vC v1 v0 _ (Or.inl t.2), hvL_eq vC v1 v0 _ (Or.inl t.2)]
      · refine Finset.prod_congr rfl fun b _ => ?_
        congr 1; funext t
        have hpt : D.part b.1.1 t.1 = b.1.2 := (Finset.mem_filter.mp t.2).2
        exact hvL_eq vC v1 v0 _ (Or.inr (by simpa [hpt] using b.2))
  -- Bound rank by `Fintype.card Cut`.
  have hrank : (D.flattening side T J).rank ≤ Fintype.card Cut := by
    rw [hfac]
    exact (Matrix.rank_mul_le_right L2 L1).trans (Matrix.rank_le_card_height L1)
  -- Bound `Fintype.card IntC ≤ k`.
  have hint_card : Fintype.card IntC ≤ k := by
    rw [Fintype.card_subtype]
    have heq : (univ.filter fun p : Fin 3 × Fin k => bSide ⟨p.1, D.part p.1 p.2⟩ ≠ tSide p.2).card =
        ∑ t : Fin k, ∑ i : Fin 3, if bSide ⟨i, D.part i t⟩ ≠ tSide t then 1 else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
    rw [heq]
    calc ∑ t : Fin k, ∑ i : Fin 3, (if bSide ⟨i, D.part i t⟩ ≠ tSide t then 1 else 0)
        ≤ ∑ _t : Fin k, 1 := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [Fin.sum_univ_three]
          simpa [tSide, bne_iff_ne] using
            maj3_disagree_le_one (bSide ⟨0, D.part 0 t⟩) (bSide ⟨1, D.part 1 t⟩) (bSide ⟨2, D.part 2 t⟩)
      _ = k := by simp
  -- Bound `card C0 * card C1 ≤ ∏_b min(C(n, d'), C(n, d' + c))`.
  have hopen_card :
      Fintype.card ((e : C0) → D.EdgeSpace e.1) * Fintype.card ((e : C1) → D.EdgeSpace e.1) ≤
      ∏ b : D.Block, min (Nat.choose n (D.d' b.1 b.2)) (Nat.choose n (D.d' b.1 b.2 + D.c b)) := by
    simp only [Fintype.card_pi]
    rw [prod_subtype_eq_filter (fun e : D.Edge => side e = false ∧ bSide e.1 = true) (fun e => Fintype.card (D.EdgeSpace e)),
        prod_subtype_eq_filter (fun e : D.Edge => side e = true ∧ bSide e.1 = false) (fun e => Fintype.card (D.EdgeSpace e))]
    have hdisj : Disjoint
        (univ.filter fun e : D.Edge => side e = false ∧ bSide e.1 = true)
        (univ.filter fun e : D.Edge => side e = true ∧ bSide e.1 = false) := by
      rw [Finset.disjoint_filter]; intro e _ h1 h2; exact absurd (h1.1.symm.trans h2.1) (by decide)
    rw [← Finset.prod_union hdisj]
    have hunion : (univ.filter fun e : D.Edge => side e = false ∧ bSide e.1 = true) ∪
        (univ.filter fun e : D.Edge => side e = true ∧ bSide e.1 = false) =
        univ.filter fun e : D.Edge => side e ≠ bSide e.1 := by
      ext e
      simp only [mem_union, mem_filter, mem_univ, true_and, ne_eq]
      cases side e <;> cases bSide e.1 <;> simp
    rw [hunion, Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_le_prod' fun b _ => ?_
    rw [Fintype.prod_bool]
    simp only [EdgeSpace, ↓reduceIte, Bool.false_eq_true, card_subtype_card, bSide]
    have h1 : 1 ≤ Nat.choose n (D.d' b.1 b.2) := Nat.choose_pos (by have := D.deg_le b.1 b.2; omega)
    have h2 : 1 ≤ Nat.choose n (D.d' b.1 b.2 + D.c b) := Nat.choose_pos (D.deg_le b.1 b.2)
    by_cases hge : Nat.choose n (D.d' b.1 b.2) ≤ Nat.choose n (D.d' b.1 b.2 + D.c b)
    · cases ht : side (b, true) <;> cases hf : side (b, false) <;>
        simp [ht, hf, hge, le_min_iff] <;> omega
    · have hlt : Nat.choose n (D.d' b.1 b.2 + D.c b) ≤ Nat.choose n (D.d' b.1 b.2) := by omega
      cases ht : side (b, true) <;> cases hf : side (b, false) <;>
        simp [ht, hf, hge, hlt, le_min_iff] <;> omega
  have hpow_le : n ^ Fintype.card IntC ≤ n ^ k := by
    by_cases hk : k = 0
    · have hc0 : Fintype.card IntC = 0 := by omega
      simp [hc0, hk]
    · have hn_pos : 1 ≤ n := by
        have := D.deg_le 0 (D.part 0 ⟨0, Nat.pos_of_ne_zero hk⟩)
        have := D.c_pos ⟨0, D.part 0 ⟨0, Nat.pos_of_ne_zero hk⟩⟩
        simp only [c, blockSet] at this; omega
      exact Nat.pow_le_pow_right hn_pos hint_card
  have hcut_card : Fintype.card Cut ≤
      n ^ k * ∏ b : D.Block, min (Nat.choose n (D.d' b.1 b.2)) (Nat.choose n (D.d' b.1 b.2 + D.c b)) := by
    simp only [Cut, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_assoc]
    rw [mul_comm (n ^ k)]
    exact Nat.mul_le_mul hopen_card hpow_le
  have hb_pos : (0 : ℝ) < (D.denom : ℝ) := by exact_mod_cast D.denom_pos
  have hnat : ((D.flattening side T J).rank : ℝ) ≤
      (n : ℝ) ^ k * ∏ b : D.Block,
        (min (Nat.choose n (D.d' b.1 b.2)) (Nat.choose n (D.d' b.1 b.2 + D.c b)) : ℝ) := by
    exact_mod_cast hrank.trans hcut_card
  calc ((D.flattening side T J).rank : ℝ) / (D.denom : ℝ)
      ≤ ((n : ℝ) ^ k * ∏ b : D.Block,
          (min (Nat.choose n (D.d' b.1 b.2)) (Nat.choose n (D.d' b.1 b.2 + D.c b)) : ℝ)) / (D.denom : ℝ) :=
        div_le_div_of_nonneg_right hnat hb_pos.le
    _ = (n : ℝ) ^ k * ∏ b : D.Block,
          (min (Nat.choose n (D.d' b.1 b.2)) (Nat.choose n (D.d' b.1 b.2 + D.c b)) : ℝ) /
            (Nat.choose (n - D.c b) (D.d' b.1 b.2) : ℝ) := by
        rw [mul_div_assoc, denom, Nat.cast_prod, prod_div_distrib]
    _ = _ := by
        congr 1; refine prod_congr rfl fun b _ => (choose_ratios_real (D.deg_le b.1 b.2)).2.2.1

/-! ## Section 3: Convexity and Proof of Theorem 1.4 -/

private lemma convexOn_log_one_add_exp : ConvexOn ℝ Set.univ (fun u : ℝ => Real.log (1 + Real.exp u)) := by
  have hd1 : ∀ u : ℝ, HasDerivAt (fun x => Real.log (1 + Real.exp x))
      (Real.exp u / (1 + Real.exp u)) u := fun u => by
    have hpos : 0 < 1 + Real.exp u := by positivity
    simpa [one_mul] using ((Real.hasDerivAt_exp u).const_add 1).log hpos.ne'
  have hd2 : ∀ u : ℝ, HasDerivAt (fun x => Real.exp x / (1 + Real.exp x))
      (Real.exp u / (1 + Real.exp u) ^ 2) u := fun u => by
    have hpos : 0 < 1 + Real.exp u := by positivity
    have h := (Real.hasDerivAt_exp u).div ((Real.hasDerivAt_exp u).const_add 1) hpos.ne'
    convert h using 1; ring
  apply convexOn_of_deriv2_nonneg convex_univ
  · have hd : Differentiable ℝ (fun x => Real.log (1 + Real.exp x)) :=
      fun u => (hd1 u).differentiableAt
    exact hd.continuous.continuousOn
  · intro u _; exact (hd1 u).differentiableAt.differentiableWithinAt
  · intro u _
    have hdeq : deriv (fun x => Real.log (1 + Real.exp x)) =
        fun x => Real.exp x / (1 + Real.exp x) := funext fun x => (hd1 x).deriv
    rw [hdeq]; exact (hd2 u).differentiableAt.differentiableWithinAt
  · intro u _
    have hdeq : deriv (fun x => Real.log (1 + Real.exp x)) =
        fun x => Real.exp x / (1 + Real.exp x) := funext fun x => (hd1 x).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hdeq, (hd2 u).deriv]
    positivity

/-- Theorem 1.4, equation (1.8): universal ratio bound strictly below `(2n(1 + 1/n)^2)^k`. -/
theorem theorem14_ratio {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (D : KKData n k)
    (side : D.Edge → Bool) (T : Fin n → Fin n → Fin n → ℂ)
    (J : ∀ b : D.Block, D.FPlus b → D.FMinus b → ({t // t ∈ D.blockSet b} → Fin n) → ℂ) :
    ((D.flattening side T J).rank : ℝ) / (D.denom : ℝ) <
      (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hb_pos : (0 : ℝ) < (D.denom : ℝ) := by exact_mod_cast D.denom_pos
  have hrhs_pos : 0 < (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k := by positivity
  by_cases hrz : (D.flattening side T J).rank = 0
  · simp only [hrz, Nat.cast_zero, zero_div]; exact hrhs_pos
  have hR_pos : 0 < ((D.flattening side T J).rank : ℝ) / (D.denom : ℝ) := by
    have : 0 < (D.flattening side T J).rank := Nat.pos_of_ne_zero hrz
    positivity
  -- Index set `𝒯` of `3k` triples `(b, ℓ)` with `ℓ < c b`.
  let 𝒯 := Σ b : D.Block, Fin (D.c b)
  let N : 𝒯 → ℝ := fun τ => (n : ℝ) - (τ.2.1 : ℝ)
  let a : 𝒯 → ℝ := fun τ => (max (D.d' τ.1.1 τ.1.2 + D.c τ.1) (n - D.d' τ.1.1 τ.1.2) : ℕ) - (τ.2.1 : ℝ)
  let b_ : 𝒯 → ℝ := fun τ => (min (D.d' τ.1.1 τ.1.2 + D.c τ.1) (n - D.d' τ.1.1 τ.1.2) : ℕ) - (τ.2.1 : ℝ)
  let z : 𝒯 → ℝ := fun τ => b_ τ / a τ
  let y : 𝒯 → ℝ := fun τ => N τ / a τ
  let u : 𝒯 → ℝ := fun τ => Real.log (z τ)
  let θ : 𝒯 → ℝ := fun τ => -u τ / Real.log (n : ℝ)
  let S : ℝ := ∑ τ : 𝒯, θ τ
  have hcard : (Fintype.card 𝒯 : ℝ) = 3 * (k : ℝ) := by
    simp only [𝒯, Fintype.card_sigma, Fintype.card_fin]
    exact_mod_cast D.sum_c_total
  have hprops : ∀ τ : 𝒯, 1 ≤ b_ τ ∧ b_ τ ≤ a τ ∧ a τ ≤ N τ ∧ N τ ≤ (n : ℝ) ∧
      y τ < 1 + z τ ∧ 0 ≤ θ τ ∧ θ τ ≤ 1 := by
    intro τ
    have hdeg : D.d' τ.1.1 τ.1.2 + D.c τ.1 ≤ n := D.deg_le τ.1.1 τ.1.2
    have hℓ := τ.2.2
    set M := max (D.d' τ.1.1 τ.1.2 + D.c τ.1) (n - D.d' τ.1.1 τ.1.2)
    set m := min (D.d' τ.1.1 τ.1.2 + D.c τ.1) (n - D.d' τ.1.1 τ.1.2)
    have hcm : D.c τ.1 ≤ m := le_min (by omega) (by omega)
    have hmM : m ≤ M := min_le_max
    have hMn : M ≤ n := max_le hdeg (by omega)
    have hMm : M + m = n + D.c τ.1 := by omega
    have hb1 : 1 ≤ b_ τ := by
      have : 1 + τ.2.1 ≤ m := by omega
      have : (1 : ℝ) + τ.2.1 ≤ m := by exact_mod_cast this
      simp only [b_]; linarith
    have hba : b_ τ ≤ a τ := by
      have : (m : ℝ) ≤ M := by exact_mod_cast hmM
      simp only [b_, a]; linarith
    have haN : a τ ≤ N τ := by
      have : (M : ℝ) ≤ n := by exact_mod_cast hMn
      simp only [a, N]; linarith
    have hNn : N τ ≤ (n : ℝ) := by simp only [N]; linarith [Nat.cast_nonneg (α := ℝ) τ.2.1]
    have ha_pos : 0 < a τ := by linarith
    have hb_pos' : 0 < b_ τ := by linarith
    have hy : y τ < 1 + z τ := by
      simp only [y, z]
      rw [one_add_div ha_pos.ne', div_lt_div_iff_of_pos_right ha_pos]
      have : (M : ℝ) + m = n + D.c τ.1 := by exact_mod_cast hMm
      have hℓc : (τ.2.1 : ℝ) + 1 ≤ D.c τ.1 := by exact_mod_cast (show τ.2.1 + 1 ≤ D.c τ.1 by omega)
      simp only [N, a, b_]; linarith
    have hz_hi : z τ ≤ 1 := (div_le_one ha_pos).mpr hba
    have hz_lo : (n : ℝ)⁻¹ ≤ z τ := by
      simp only [z]
      rw [inv_le_comm₀ hn_pos (div_pos hb_pos' ha_pos), inv_div, div_le_iff₀ hb_pos']
      nlinarith
    have hu_hi : u τ ≤ 0 := Real.log_nonpos (div_pos hb_pos' ha_pos).le hz_hi
    have hu_lo : -Real.log (n : ℝ) ≤ u τ := by
      rw [← Real.log_inv]
      exact Real.log_le_log (inv_pos.mpr hn_pos) hz_lo
    exact ⟨hb1, hba, haN, hNn, hy,
      div_nonneg (by linarith) hlogn.le,
      (div_le_one hlogn).mpr (by linarith)⟩
  have hne : (univ : Finset 𝒯).Nonempty := by
    have : 0 < Fintype.card 𝒯 := by
      have : (0 : ℝ) < (Fintype.card 𝒯 : ℝ) := by rw [hcard]; positivity
      exact_mod_cast this
    exact Fintype.card_pos_iff.mp this |> fun ⟨τ⟩ => ⟨τ, mem_univ τ⟩
  -- Compare `log R` with `log (bound A)` and `log (bound B)`.
  have hlogA : Real.log (((D.flattening side T J).rank : ℝ) / (D.denom : ℝ)) <
      ∑ τ : 𝒯, Real.log (1 + Real.exp (u τ)) + (S / 2) * Real.log (n : ℝ) := by
    have hA := D.ambient_rank_bound side T J
    have hprod_eq : (∏ b : D.Block, ∏ ℓ ∈ range (D.c b),
          ((n : ℝ) - ℓ) / Real.sqrt ((((max (D.d' b.1 b.2 + D.c b) (n - D.d' b.1 b.2) : ℕ) : ℝ) - ℓ) *
            (((min (D.d' b.1 b.2 + D.c b) (n - D.d' b.1 b.2) : ℕ) : ℝ) - ℓ))) =
        ∏ τ : 𝒯, y τ / Real.sqrt (z τ) := by
      symm
      rw [Fintype.prod_sigma (fun τ : 𝒯 => y τ / Real.sqrt (z τ))]
      refine prod_congr rfl fun b _ => ?_
      rw [← Fin.prod_univ_eq_prod_range
        (fun ℓ => ((n : ℝ) - (ℓ : ℝ)) / Real.sqrt
          ((((max (D.d' b.1 b.2 + D.c b) (n - D.d' b.1 b.2) : ℕ) : ℝ) - (ℓ : ℝ)) *
           (((min (D.d' b.1 b.2 + D.c b) (n - D.d' b.1 b.2) : ℕ) : ℝ) - (ℓ : ℝ)))) (D.c b)]
      refine prod_congr rfl fun ℓ _ => ?_
      have hp := hprops ⟨b, ℓ⟩
      have ha_pos : 0 < a ⟨b, ℓ⟩ := by linarith
      have hb_pos' : 0 < b_ ⟨b, ℓ⟩ := by linarith
      have hsq_a := Real.sqrt_pos.mpr ha_pos
      have hsq_b := Real.sqrt_pos.mpr hb_pos'
      simp only [y, z, N, a, b_] at ha_pos hb_pos' hsq_a hsq_b ⊢
      rw [Real.sqrt_div hb_pos'.le, Real.sqrt_mul ha_pos.le]
      field_simp [ha_pos.ne', hsq_a.ne', hsq_b.ne']
      rw [Real.sq_sqrt ha_pos.le]
    rw [hprod_eq] at hA
    have hlt_prod : (∏ τ : 𝒯, y τ / Real.sqrt (z τ)) <
        ∏ τ : 𝒯, (1 + Real.exp (u τ)) / Real.sqrt (z τ) := by
      refine Finset.prod_lt_prod_of_nonempty ?_ ?_ hne
      · intro τ _; have hp := hprops τ
        exact div_pos (div_pos (by linarith) (by linarith)) (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith)))
      · intro τ _; have hp := hprops τ
        have hz_pos : 0 < z τ := div_pos (by linarith) (by linarith)
        rw [show Real.exp (u τ) = z τ from Real.exp_log hz_pos]
        exact div_lt_div_of_pos_right hp.2.2.2.2.1 (Real.sqrt_pos.mpr hz_pos)
    have hlog := Real.log_lt_log hR_pos (hA.trans_lt hlt_prod)
    rw [Real.log_prod (fun τ _ => by
      have hp := hprops τ
      have hz_pos : 0 < z τ := div_pos (by linarith) (by linarith)
      exact (div_pos (by positivity) (Real.sqrt_pos.mpr hz_pos)).ne')] at hlog
    have hsum_eq : (∑ τ : 𝒯, Real.log ((1 + Real.exp (u τ)) / Real.sqrt (z τ))) =
        ∑ τ : 𝒯, Real.log (1 + Real.exp (u τ)) + (S / 2) * Real.log (n : ℝ) := by
      have hterm : ∀ τ : 𝒯, Real.log ((1 + Real.exp (u τ)) / Real.sqrt (z τ)) =
          Real.log (1 + Real.exp (u τ)) + (θ τ / 2) * Real.log (n : ℝ) := by
        intro τ
        have hp := hprops τ
        have hz_pos : 0 < z τ := div_pos (by linarith) (by linarith)
        rw [Real.log_div (by positivity) (Real.sqrt_pos.mpr hz_pos).ne', Real.log_sqrt hz_pos.le]
        simp only [θ, u]; field_simp [hlogn.ne']; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    linarith
  have hlogB : Real.log (((D.flattening side T J).rank : ℝ) / (D.denom : ℝ)) <
      ∑ τ : 𝒯, Real.log (1 + Real.exp (u τ)) + (k : ℝ) * Real.log (n : ℝ) := by
    have hB := D.lemma_mincut side T J
    have hprod_eq : (∏ b : D.Block, ∏ ℓ ∈ range (D.c b),
          ((n : ℝ) - ℓ) / ((max (D.d' b.1 b.2 + D.c b) (n - D.d' b.1 b.2) : ℕ) - (ℓ : ℝ))) =
        ∏ τ : 𝒯, y τ := by
      symm
      rw [Fintype.prod_sigma (fun τ : 𝒯 => y τ)]
      refine prod_congr rfl fun b _ => ?_
      rw [← Fin.prod_univ_eq_prod_range
        (fun ℓ => ((n : ℝ) - (ℓ : ℝ)) / ((max (D.d' b.1 b.2 + D.c b) (n - D.d' b.1 b.2) : ℕ) - (ℓ : ℝ))) (D.c b)]
    rw [hprod_eq] at hB
    have hlt_prod : (n : ℝ) ^ k * (∏ τ : 𝒯, y τ) <
        (n : ℝ) ^ k * ∏ τ : 𝒯, (1 + Real.exp (u τ)) := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      refine Finset.prod_lt_prod_of_nonempty ?_ ?_ hne
      · intro τ _; have hp := hprops τ; exact div_pos (by linarith) (by linarith)
      · intro τ _; have hp := hprops τ
        rw [show Real.exp (u τ) = z τ from Real.exp_log (div_pos (by linarith) (by linarith))]
        exact hp.2.2.2.2.1
    have hlog := Real.log_lt_log hR_pos (hB.trans_lt hlt_prod)
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity),
      Real.log_pow, Real.log_prod (fun _ _ => by positivity)] at hlog
    linarith
  -- Secant bound on `[-log n, 0]` via convexity of `log (1 + exp u)`.
  have hconv : ∑ τ : 𝒯, Real.log (1 + Real.exp (u τ)) ≤
      S * Real.log (1 + 1 / (n : ℝ)) + (3 * (k : ℝ) - S) * Real.log 2 := by
    have hterm : ∀ τ : 𝒯, Real.log (1 + Real.exp (u τ)) ≤
        θ τ * Real.log (1 + 1 / (n : ℝ)) + (1 - θ τ) * Real.log 2 := by
      intro τ
      have hp := hprops τ
      have hcomb := convexOn_log_one_add_exp.2 (Set.mem_univ (-Real.log (n : ℝ))) (Set.mem_univ (0 : ℝ))
        hp.2.2.2.2.2.1 (by linarith : 0 ≤ 1 - θ τ) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, Real.exp_neg,
        Real.exp_log hn_pos] at hcomb
      have hu_eq : θ τ * -Real.log (n : ℝ) = u τ := by simp only [θ]; field_simp [hlogn.ne']
      rw [hu_eq, ← one_div] at hcomb
      linarith
    calc ∑ τ : 𝒯, Real.log (1 + Real.exp (u τ))
        ≤ ∑ τ : 𝒯, (θ τ * Real.log (1 + 1 / (n : ℝ)) + (1 - θ τ) * Real.log 2) :=
          Finset.sum_le_sum fun τ _ => hterm τ
      _ = S * Real.log (1 + 1 / (n : ℝ)) + (3 * (k : ℝ) - S) * Real.log 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          congr 2
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one, hcard]
  -- Peak at `S = 2k`.
  have hlog_rhs : Real.log ((2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k) =
      2 * (k : ℝ) * Real.log (1 + 1 / (n : ℝ)) + (k : ℝ) * Real.log 2 +
        (k : ℝ) * Real.log (n : ℝ) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hn_pos.ne', Real.log_pow]
    push_cast; ring
  have hpeak : Real.log (((D.flattening side T J).rank : ℝ) / (D.denom : ℝ)) <
      Real.log ((2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k) := by
    rw [hlog_rhs]
    by_cases hS : S ≤ 2 * (k : ℝ)
    · have hslope : 0 < Real.log (1 + 1 / (n : ℝ)) - Real.log 2 + Real.log (n : ℝ) / 2 := by
        have heq : Real.log (1 + 1 / (n : ℝ)) - Real.log 2 + Real.log (n : ℝ) / 2 =
            Real.log ((1 + 1 / (n : ℝ)) * Real.sqrt (n : ℝ) / 2) := by
          rw [Real.log_div (by positivity) (by norm_num),
            Real.log_mul (by positivity) (Real.sqrt_pos.mpr hn_pos).ne', Real.log_sqrt hn_pos.le]
          ring
        rw [heq]
        apply Real.log_pos
        rw [one_lt_div (by norm_num)]
        have hsq : (2 : ℝ) ^ 2 < ((1 + 1 / (n : ℝ)) * Real.sqrt (n : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le]
          have : (1 + 1 / (n : ℝ)) ^ 2 * (n : ℝ) - 4 = ((n : ℝ) - 1) ^ 2 / (n : ℝ) := by
            field_simp [hn_pos.ne']; ring
          have : 0 < ((n : ℝ) - 1) ^ 2 / (n : ℝ) := div_pos (by nlinarith) hn_pos
          linarith
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      nlinarith
    · have hslope : 0 < Real.log 2 - Real.log (1 + 1 / (n : ℝ)) := by
        rw [sub_pos]
        apply Real.log_lt_log (by positivity)
        have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn_r
        linarith
      nlinarith
  exact (Real.log_lt_log_iff hR_pos hrhs_pos).mp hpeak

/-- The clique-union graph `G` on `Fin k` associated to a Kronecker--Koszul diagram. -/
def kkGraph (D : KKData n k) : SimpleGraph (Fin k) where
  Adj t₁ t₂ := t₁ ≠ t₂ ∧ ∃ i : Fin 3, D.part i t₁ = D.part i t₂
  symm _ _ h := ⟨h.1.symm, h.2.imp fun _ hi => hi.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Chromatic polynomial evaluation `F_G(r) ≥ (r - k + 1)^k` for all `r ≥ k`. -/
lemma chromatic_ge_pow (D : KKData n k) {r : ℕ} (hr : k ≤ r) :
    (r - k + 1) ^ k ≤ Fintype.card (D.kkGraph.Coloring (Fin r)) := by
  classical
  let inj : (Fin k ↪ Fin r) → D.kkGraph.Coloring (Fin r) := fun f =>
    SimpleGraph.Coloring.mk f fun h => f.injective.ne h.1
  have hinj : Function.Injective inj := by
    intro f₁ f₂ h; ext t; exact congrArg Fin.val (congrFun (congrArg DFunLike.coe h) t)
  have h1 : Fintype.card (Fin k ↪ Fin r) ≤ Fintype.card (D.kkGraph.Coloring (Fin r)) :=
    Fintype.card_le_of_injective inj hinj
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin] at h1
  have h2 : (r - k + 1) ^ k ≤ r.descFactorial k := by
    rw [← prod_sub_eq_descFactorial,
      show (r - k + 1) ^ k = ∏ _ℓ ∈ range k, (r - k + 1) by simp]
    refine Finset.prod_le_prod' fun ℓ hℓ => ?_
    rw [mem_range] at hℓ; omega
  exact h2.trans h1

/-- Theorem 1.4, equation (1.9): any `r ≥ 1` satisfying criterion (1.7) obeys
`r < 2n(1 + 1/n)^2 + k - 1`. -/
theorem theorem14_border_rank {n k r : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (_hr : 1 ≤ r)
    (D : KKData n k) (side : D.Edge → Bool) (T : Fin n → Fin n → Fin n → ℂ)
    (J : ∀ b : D.Block, D.FPlus b → D.FMinus b → ({t // t ∈ D.blockSet b} → Fin n) → ℂ)
    (hcert : (Fintype.card (D.kkGraph.Coloring (Fin r)) : ℝ) * (D.denom : ℝ) <
      ((D.flattening side T J).rank : ℝ)) :
    (r : ℝ) < 2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2 + (k : ℝ) - 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  by_cases hrk : r < k
  · have hlt_r : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show r + 1 ≤ k by omega)
    have hpos : 0 < 2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2 := by positivity
    linarith
  · push_neg at hrk
    have hb_pos : (0 : ℝ) < (D.denom : ℝ) := by exact_mod_cast D.denom_pos
    have hrat := theorem14_ratio hn hk D side T J
    have hfg : ((r - k + 1 : ℕ) : ℝ) ^ k ≤
        (Fintype.card (D.kkGraph.Coloring (Fin r)) : ℝ) := by
      exact_mod_cast D.chromatic_ge_pow hrk
    have hlt_pow : ((r - k + 1 : ℕ) : ℝ) ^ k < (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k :=
      hfg.trans_lt (((lt_div_iff₀ hb_pos).mpr hcert).trans hrat)
    have hlt : ((r - k + 1 : ℕ) : ℝ) < 2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2 := by
      by_contra hge; push_neg at hge
      exact not_le_of_gt hlt_pow (pow_le_pow_left₀ (by positivity) hge k)
    have hcast : ((r - k + 1 : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hrk, Nat.cast_one]
    linarith

end KKData

end FlatteningBarriers
