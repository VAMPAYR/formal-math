import QuadraticRigidity.Prelims
import QuadraticRigidity.BoolCircuit

/-!
# Universal All-`n` Dickson Normal Form and Arbitrary-Depth Quadratic Rigidity over `F_2`

Machine-checked characteristic-2 quadratic normal form and `m`-gate arbitrary-depth
multiplicative-complexity rigidity theorems for ALL `n m : Nat`, using only the Lean 4
core kernel (`Init`, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).

## Main Definitions & Theorems
1. `QuadPoly`, `evalQuad`, `IsQuad`, `quadPoly_unique`: Exact strictly-upper-triangular
   quadratic Boolean polynomial representation and uniqueness.
2. `IsRankLe2Quad`, `altMat`, `isRankLe2Quad_altMat_rank_le_2`: Every rank-≤-2 quadratic
   function `evalQuad Q` has alternating matrix `altMat Q` of `F_2`-rank at most `2`.
3. `F2LinearEquiv`, `F2AffineEquiv`, `evalDickson`, `dickson_normal_form_universal`:
   Every quadratic polynomial on `n` bits is affinely equivalent (`F2AffineEquiv n`)
   to a canonical Dickson normal form `(⨁_{t < r} x_{2t} x_{2t+1}) ⊕ tail ⊕ c`.
   (Includes `dickson_counterexample_pure_linear` proving `x_0 x_1 ⊕ x_0 ⊕ x_1` cannot be
   reduced to `evalDickson` by a purely linear bijection fixing `0`.)
4. `universal_quad_product_rigidity`: For all `n` and all quadratic `P1, P2` whose product
   `P1 && P2` is quadratic, `(P1 x && P2 x) = (c1 && P1 x) ⊕ (c2 && P2 x) ⊕ R x` with
   `IsRankLe2Quad R`.
5. `LinIndepModAffine`, `full_dim_gates_in_span_and_quad`: In any `m`-gate circuit computing
   `m` quadratics linearly independent modulo affine functions, every AND gate lies in
   `span(F) mod affine` and is quadratic.
6. `universal_m_gate_quadratic_rigidity_in_span`: Under the same
   hypotheses, `HasMC F m` implies there exist `m` coefficient vectors `W : Fin m → Fin m → Bool`
   spanning `F_2^m` such that every `⨁_r W t r && F r x` satisfies `IsRankLe2Quad`.
7. `mc_gt_of_dual_blocks_rank2` & `mc_gt_of_dual_blocks_altMat_rank2`: Direct contrapositives:
   a nonzero dual vector `u` blocking `IsRankLe2Quad` (or `HasF2Factor (altMat ·) 2`) on the
   affine hyperplane `{w | u · w = 1}` refutes `HasMC F m`.
-/

namespace QuadraticRigidity.DicksonAndQuad

open QuadraticRigidity.Prelims
open QuadraticRigidity.BoolCircuit

/-! ## Section 1: Quadratic Polynomials, Discrete Derivatives, Uniqueness, and `altMat` -/

/-- Entrywise XOR of two `n`-bit vectors. -/
def xorVec {n : Nat} (x y : BitString n) : BitString n :=
  fun i => xor (x i) (y i)

/-- Pair basis vector `e_i ⊕ e_j` in `BitString n`. -/
def pairBit {n : Nat} (i j : Fin n) : BitString n :=
  fun t => xor (decide (t = i)) (decide (t = j))

/-- Strictly-upper-triangular representation of a degree-≤-2 Boolean polynomial on `n` bits. -/
structure QuadPoly (n : Nat) where
  const : Bool
  lin : Fin n → Bool
  quad : Fin n → Fin n → Bool

/-- Evaluate a `QuadPoly n` on `x : BitString n`. -/
def evalQuad {n : Nat} (Q : QuadPoly n) (x : BitString n) : Bool :=
  xor Q.const
    (xor (xorSum n (fun i => Q.lin i && x i))
         (xorSum n (fun i => xorSum n (fun j =>
           if i.val < j.val then Q.quad i j && (x i && x j) else false))))

/-- Predicate that a Boolean function `f : BitString n → Bool` is quadratic (degree ≤ 2). -/
def IsQuad {n : Nat} (f : BitString n → Bool) : Prop :=
  ∃ Q : QuadPoly n, ∀ x, f x = evalQuad Q x

/-- Alternating (symmetric, zero-diagonal) bilinear matrix associated to `Q : QuadPoly n`. -/
def altMat {n : Nat} (Q : QuadPoly n) : F2Matrix n n :=
  fun i j =>
    if i.val < j.val then Q.quad i j
    else if j.val < i.val then Q.quad j i
    else false

theorem altMat_symm {n : Nat} (Q : QuadPoly n) (i j : Fin n) :
    altMat Q i j = altMat Q j i := by
  unfold altMat
  by_cases h1 : i.val < j.val
  · have h2 : ¬ (j.val < i.val) := by omega
    simp [h1, h2]
  · by_cases h2 : j.val < i.val
    · simp [h1, h2]
    · simp [h1, h2]

theorem altMat_diag {n : Nat} (Q : QuadPoly n) (i : Fin n) :
    altMat Q i i = false := by
  unfold altMat
  simp

/-- Predicate that `f` is a rank-≤-2 quadratic function: affine plus a product of two linear forms. -/
def IsRankLe2Quad {n : Nat} (f : BitString n → Bool) : Prop :=
  ∃ (a b : Fin n → Bool) (c : Bool) (l : Fin n → Bool),
    ∀ x, f x = xor (xor c (xorSum n (fun i => l i && x i)))
                   (xorSum n (fun i => a i && x i) && xorSum n (fun i => b i && x i))

/-- First discrete partial derivative of `f` with respect to coordinate `v`. -/
def deriv1 {n : Nat} (f : BitString n → Bool) (v : Fin n) (x : BitString n) : Bool :=
  xor (f (setCoord x v true)) (f (setCoord x v false))

theorem deriv1_congr {n : Nat} {f g : BitString n → Bool} (h : ∀ x, f x = g x) (v : Fin n) (x : BitString n) :
    deriv1 f v x = deriv1 g v x := by
  unfold deriv1
  rw [h, h]

theorem deriv1_const {n : Nat} (c : Bool) (v : Fin n) (x : BitString n) :
    deriv1 (fun _ => c) v x = false := by
  unfold deriv1
  exact bool_xor_self c

theorem deriv1_xor {n : Nat} (f g : BitString n → Bool) (v : Fin n) (x : BitString n) :
    deriv1 (fun z => xor (f z) (g z)) v x = xor (deriv1 f v x) (deriv1 g v x) := by
  unfold deriv1
  exact bool_xor_four_swap _ _ _ _

theorem deriv1_indep {n : Nat} (f : BitString n → Bool) (v : Fin n)
    (h : ∀ x b, f (setCoord x v b) = f x) (x : BitString n) :
    deriv1 f v x = false := by
  unfold deriv1
  rw [h x true, h x false, bool_xor_self]

theorem deriv1_linear {n : Nat} (c : Bool) (a : Fin n → Bool) (v : Fin n) (x : BitString n) :
    deriv1 (fun z => xor c (xorSum n (fun i => a i && z i))) v x = a v := by
  unfold deriv1
  dsimp only
  rw [xorSum_split_at v (fun i => a i && setCoord x v true i)]
  rw [xorSum_split_at v (fun i => a i && setCoord x v false i)]
  rw [setCoord_self, setCoord_self, bool_and_true, bool_and_false, bool_false_xor]
  have hrest : xorSum n (fun i => if i = v then false else a i && setCoord x v true i) =
      xorSum n (fun i => if i = v then false else a i && setCoord x v false i) := by
    apply xorSum_congr
    intro i
    by_cases hi : i = v
    · simp [hi]
    · simp [hi, setCoord_ne x v i true hi, setCoord_ne x v i false hi]
  rw [hrest]
  generalize xorSum n (fun i => if i = v then false else a i && setCoord x v false i) = R
  cases c <;> cases a v <;> cases R <;> rfl

theorem deriv1_affine_const {n : Nat} {f : BitString n → Bool} (hf : IsAffine f) (v : Fin n) :
    ∃ k : Bool, ∀ x, deriv1 f v x = k := by
  obtain ⟨c, a, hca⟩ := hf
  refine ⟨a v, fun x => ?_⟩
  rw [deriv1_congr hca v x, deriv1_linear]

theorem deriv1_deriv1_affine {n : Nat} {f : BitString n → Bool} (hf : IsAffine f)
    (u v : Fin n) (x : BitString n) :
    deriv1 (deriv1 f v) u x = false := by
  obtain ⟨k, hk⟩ := deriv1_affine_const hf v
  rw [deriv1_congr hk u x, deriv1_const]

theorem evalQuad_zero {n : Nat} (Q : QuadPoly n) :
    evalQuad Q (zeroBit n) = Q.const := by
  unfold evalQuad zeroBit
  have h1 : xorSum n (fun i => Q.lin i && false) = false := by
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
    intro i; exact bool_and_false _
  have h2 : xorSum n (fun i => xorSum n (fun j =>
      if i.val < j.val then Q.quad i j && (false && false) else false)) = false := by
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
    intro i
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
    intro j
    split <;> simp
  rw [h1, h2, bool_xor_false, bool_xor_false]

theorem evalQuad_unit {n : Nat} (Q : QuadPoly n) (p : Fin n) :
    evalQuad Q (unitBit p) = xor Q.const (Q.lin p) := by
  unfold evalQuad unitBit
  have h1 : xorSum n (fun i => Q.lin i && decide (i = p)) = Q.lin p := by
    have hc : xorSum n (fun i => Q.lin i && decide (i = p)) =
        xorSum n (fun i => decide (i = p) && Q.lin i) := by
      apply xorSum_congr; intro i; exact bool_and_comm _ _
    rw [hc]
    exact xorSum_decide_eq p Q.lin
  have h2 : xorSum n (fun i => xorSum n (fun j =>
      if i.val < j.val then Q.quad i j && (decide (i = p) && decide (j = p)) else false)) = false := by
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
    intro i
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
    intro j
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      by_cases hi : i = p
      · subst hi
        have hj : j ≠ i := fun e => Nat.ne_of_lt hlt (congrArg Fin.val e).symm
        simp [hj]
      · simp [hi]
    · simp [hlt]
  rw [h1, h2, bool_xor_false]

theorem evalQuad_pair {n : Nat} (Q : QuadPoly n) (p q : Fin n) (hpq : p.val < q.val) :
    evalQuad Q (pairBit p q) = xor Q.const (xor (xor (Q.lin p) (Q.lin q)) (Q.quad p q)) := by
  unfold evalQuad pairBit
  have hne : p ≠ q := fun e => Nat.ne_of_lt hpq (congrArg Fin.val e)
  have h1 : xorSum n (fun i => Q.lin i && xor (decide (i = p)) (decide (i = q))) =
      xor (Q.lin p) (Q.lin q) := by
    have ha : xorSum n (fun i => Q.lin i && xor (decide (i = p)) (decide (i = q))) =
        xor (xorSum n (fun i => decide (i = p) && Q.lin i))
            (xorSum n (fun i => decide (i = q) && Q.lin i)) := by
      rw [← xorSum_xor]
      apply xorSum_congr
      intro i
      rw [bool_and_xor_left, bool_and_comm (Q.lin i), bool_and_comm (Q.lin i)]
    rw [ha, xorSum_decide_eq p Q.lin, xorSum_decide_eq q Q.lin]
  have h2 : xorSum n (fun i => xorSum n (fun j =>
      if i.val < j.val then
        Q.quad i j && (xor (decide (i = p)) (decide (i = q)) && xor (decide (j = p)) (decide (j = q)))
      else false)) = Q.quad p q := by
    have hinner : ∀ i : Fin n,
        xorSum n (fun j =>
          if i.val < j.val then
            Q.quad i j && (xor (decide (i = p)) (decide (i = q)) && xor (decide (j = p)) (decide (j = q)))
          else false) =
        if i = p then Q.quad p q else false := by
      intro i
      by_cases hip : i = p
      · subst hip
        have hcongr : xorSum n (fun j =>
            if i.val < j.val then
              Q.quad i j && (xor (decide (i = i)) (decide (i = q)) && xor (decide (j = i)) (decide (j = q)))
            else false) =
            xorSum n (fun j => if j = q then Q.quad i q else false) := by
          apply xorSum_congr
          intro j
          by_cases hjq : j = q
          · subst hjq
            simp [hpq, hne, Ne.symm hne]
          · by_cases hlt : i.val < j.val
            · have hji : j ≠ i := fun e => Nat.ne_of_lt hlt (congrArg Fin.val e).symm
              simp [hlt, hji, hjq]
            · simp [hlt, hjq]
        rw [hcongr, xorSum_single_true q (Q.quad i q)]
        simp
      · simp only [hip, ↓reduceIte]
        refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
        intro j
        by_cases hlt : i.val < j.val
        · simp only [hlt, ↓reduceIte]
          by_cases hiq : i = q
          · subst hiq
            have hjp : j ≠ p := fun e => by subst e; omega
            have hjq : j ≠ i := fun e => Nat.ne_of_lt hlt (congrArg Fin.val e).symm
            simp [hjp, hjq]
          · simp [hiq]
        · simp [hlt]
    have houter : xorSum n (fun i => xorSum n (fun j =>
        if i.val < j.val then
          Q.quad i j && (xor (decide (i = p)) (decide (i = q)) && xor (decide (j = p)) (decide (j = q)))
        else false)) = xorSum n (fun i => if i = p then Q.quad p q else false) := by
      apply xorSum_congr
      exact hinner
    rw [houter]
    exact xorSum_single_true p (Q.quad p q)
  rw [h1, h2]

/-- Exact uniqueness of the strictly-upper-triangular `QuadPoly n` representation. -/
theorem quadPoly_unique {n : Nat} (Q1 Q2 : QuadPoly n)
    (h : ∀ x : BitString n, evalQuad Q1 x = evalQuad Q2 x) :
    Q1.const = Q2.const ∧
    (∀ i : Fin n, Q1.lin i = Q2.lin i) ∧
    (∀ i j : Fin n, i.val < j.val → Q1.quad i j = Q2.quad i j) := by
  have hc : Q1.const = Q2.const := by
    have h0 := h (zeroBit n)
    rw [evalQuad_zero, evalQuad_zero] at h0
    exact h0
  have hlin : ∀ i : Fin n, Q1.lin i = Q2.lin i := by
    intro i
    have hi := h (unitBit i)
    rw [evalQuad_unit, evalQuad_unit, hc] at hi
    have h' := congrArg (xor Q2.const) hi
    rw [bool_xor_cancel_left, bool_xor_cancel_left] at h'
    exact h'
  have hquad : ∀ i j : Fin n, i.val < j.val → Q1.quad i j = Q2.quad i j := by
    intro i j hij
    have hij_eq := h (pairBit i j)
    rw [evalQuad_pair Q1 i j hij, evalQuad_pair Q2 i j hij, hc, hlin i, hlin j] at hij_eq
    have h1 := congrArg (xor Q2.const) hij_eq
    rw [bool_xor_cancel_left, bool_xor_cancel_left] at h1
    have h2 := congrArg (xor (xor (Q2.lin i) (Q2.lin j))) h1
    rw [bool_xor_cancel_left, bool_xor_cancel_left] at h2
    exact h2
  exact ⟨hc, hlin, hquad⟩

/-- Exact partial derivative of `evalQuad Q` with respect to coordinate `v`. -/
theorem evalQuad_partialDeriv {n : Nat} (Q : QuadPoly n) (v : Fin n) (x : BitString n) :
    deriv1 (evalQuad Q) v x = xor (Q.lin v) (xorSum n (fun k => altMat Q v k && x k)) := by
  unfold deriv1 evalQuad
  have hlin : xor (xorSum n (fun i => Q.lin i && setCoord x v true i))
                  (xorSum n (fun i => Q.lin i && setCoord x v false i)) = Q.lin v := by
    rw [← xorSum_xor]
    have hcongr : xorSum n (fun i => xor (Q.lin i && setCoord x v true i)
                                         (Q.lin i && setCoord x v false i)) =
        xorSum n (fun i => if i = v then Q.lin v else false) := by
      apply xorSum_congr
      intro i
      by_cases hi : i = v
      · subst hi; simp [setCoord]
      · simp [hi, setCoord_ne x v i true hi, setCoord_ne x v i false hi]
    rw [hcongr]
    exact xorSum_single_true v (Q.lin v)
  have hquad :
      xor (xorSum n (fun i => xorSum n (fun j =>
            if i.val < j.val then Q.quad i j && (setCoord x v true i && setCoord x v true j) else false)))
          (xorSum n (fun i => xorSum n (fun j =>
            if i.val < j.val then Q.quad i j && (setCoord x v false i && setCoord x v false j) else false))) =
      xorSum n (fun k => altMat Q v k && x k) := by
    rw [← xorSum_xor]
    have hcombine : xorSum n (fun i =>
        xor (xorSum n (fun j => if i.val < j.val then Q.quad i j && (setCoord x v true i && setCoord x v true j) else false))
            (xorSum n (fun j => if i.val < j.val then Q.quad i j && (setCoord x v false i && setCoord x v false j) else false))) =
        xorSum n (fun i => xorSum n (fun j =>
          xor (if i = v ∧ i.val < j.val then Q.quad i j && x j else false)
              (if j = v ∧ i.val < j.val then Q.quad i j && x i else false))) := by
      apply xorSum_congr
      intro i
      rw [← xorSum_xor]
      apply xorSum_congr
      intro j
      by_cases hlt : i.val < j.val
      · by_cases hi : i = v
        · subst hi
          have hj : j ≠ i := fun e => Nat.ne_of_lt hlt (congrArg Fin.val e).symm
          simp [hlt, hj, setCoord]
        · by_cases hj : j = v
          · subst hj
            simp [hlt, hi, setCoord]
          · simp [hlt, hi, hj, setCoord]
      · simp [hlt]
    rw [hcombine]
    have hsplit : xorSum n (fun i => xorSum n (fun j =>
        xor (if i = v ∧ i.val < j.val then Q.quad i j && x j else false)
            (if j = v ∧ i.val < j.val then Q.quad i j && x i else false))) =
        xor (xorSum n (fun i => xorSum n (fun j => if i = v ∧ i.val < j.val then Q.quad i j && x j else false)))
            (xorSum n (fun i => xorSum n (fun j => if j = v ∧ i.val < j.val then Q.quad i j && x i else false))) := by
      rw [← xorSum_xor]
      apply xorSum_congr
      intro i
      exact xorSum_xor n _ _
    rw [hsplit]
    have hpart1 : xorSum n (fun i => xorSum n (fun j => if i = v ∧ i.val < j.val then Q.quad i j && x j else false)) =
        xorSum n (fun k => if v.val < k.val then Q.quad v k && x k else false) := by
      have hc : xorSum n (fun i => xorSum n (fun j => if i = v ∧ i.val < j.val then Q.quad i j && x j else false)) =
          xorSum n (fun i => if i = v then xorSum n (fun k => if v.val < k.val then Q.quad v k && x k else false) else false) := by
        apply xorSum_congr
        intro i
        by_cases hi : i = v
        · subst hi; simp
        · simp [hi, xorSum_zero]
      rw [hc]
      exact xorSum_single_true v _
    have hpart2 : xorSum n (fun i => xorSum n (fun j => if j = v ∧ i.val < j.val then Q.quad i j && x i else false)) =
        xorSum n (fun k => if k.val < v.val then Q.quad k v && x k else false) := by
      rw [xorSum_swap]
      have hc : xorSum n (fun j => xorSum n (fun i => if j = v ∧ i.val < j.val then Q.quad i j && x i else false)) =
          xorSum n (fun j => if j = v then xorSum n (fun k => if k.val < v.val then Q.quad k v && x k else false) else false) := by
        apply xorSum_congr
        intro j
        by_cases hj : j = v
        · subst hj; simp
        · simp [hj, xorSum_zero]
      rw [hc]
      exact xorSum_single_true v _
    rw [hpart1, hpart2, ← xorSum_xor]
    apply xorSum_congr
    intro k
    unfold altMat
    by_cases h1 : v.val < k.val
    · have h2 : ¬ (k.val < v.val) := by omega
      simp [h1, h2]
    · by_cases h2 : k.val < v.val
      · simp [h1, h2]
      · simp [h1, h2]
  have hrearr :
      xor (xor Q.const (xor (xorSum n (fun i => Q.lin i && setCoord x v true i))
                            (xorSum n (fun i => xorSum n (fun j =>
                              if i.val < j.val then Q.quad i j && (setCoord x v true i && setCoord x v true j) else false)))))
          (xor Q.const (xor (xorSum n (fun i => Q.lin i && setCoord x v false i))
                            (xorSum n (fun i => xorSum n (fun j =>
                              if i.val < j.val then Q.quad i j && (setCoord x v false i && setCoord x v false j) else false))))) =
      xor (xor (xorSum n (fun i => Q.lin i && setCoord x v true i))
               (xorSum n (fun i => Q.lin i && setCoord x v false i)))
          (xor (xorSum n (fun i => xorSum n (fun j =>
                  if i.val < j.val then Q.quad i j && (setCoord x v true i && setCoord x v true j) else false)))
               (xorSum n (fun i => xorSum n (fun j =>
                  if i.val < j.val then Q.quad i j && (setCoord x v false i && setCoord x v false j) else false)))) := by
    generalize Q.const = c
    generalize xorSum n (fun i => Q.lin i && setCoord x v true i) = L1
    generalize xorSum n (fun i => Q.lin i && setCoord x v false i) = L2
    generalize xorSum n (fun i => xorSum n (fun j =>
        if i.val < j.val then Q.quad i j && (setCoord x v true i && setCoord x v true j) else false)) = Q1
    generalize xorSum n (fun i => xorSum n (fun j =>
        if i.val < j.val then Q.quad i j && (setCoord x v false i && setCoord x v false j) else false)) = Q2
    cases c <;> cases L1 <;> cases L2 <;> cases Q1 <;> cases Q2 <;> rfl
  rw [hrearr, hlin, hquad]

theorem isQuad_partialDeriv {n : Nat} {f : BitString n → Bool} (hf : IsQuad f) (v : Fin n) :
    IsAffine (deriv1 f v) := by
  obtain ⟨Q, hQ⟩ := hf
  refine ⟨Q.lin v, fun k => altMat Q v k, fun x => ?_⟩
  rw [deriv1_congr hQ v x, evalQuad_partialDeriv]

theorem evalQuad_secondDeriv {n : Nat} (Q : QuadPoly n) (u v : Fin n) (x : BitString n) :
    deriv1 (deriv1 (evalQuad Q) v) u x = altMat Q v u := by
  rw [deriv1_congr (evalQuad_partialDeriv Q v) u x, deriv1_linear]

theorem quad_third_deriv_zero {n : Nat} {f : BitString n → Bool} (hf : IsQuad f)
    (w u v : Fin n) (x : BitString n) :
    deriv1 (deriv1 (deriv1 f v) u) w x = false := by
  obtain ⟨Q, hQ⟩ := hf
  have h1 : ∀ z, deriv1 f v z = deriv1 (evalQuad Q) v z := fun z => deriv1_congr hQ v z
  have h2 : ∀ z, deriv1 (deriv1 f v) u z = altMat Q v u := fun z => by
    rw [deriv1_congr h1 u z, evalQuad_secondDeriv]
  rw [deriv1_congr h2 w x, deriv1_const]

/-- Every `IsRankLe2Quad` polynomial `evalQuad Q` has `altMat Q` of `F_2`-rank at most `2`. -/
theorem isRankLe2Quad_altMat_rank_le_2 {n : Nat} (Q : QuadPoly n)
    (hr2 : IsRankLe2Quad (evalQuad Q)) :
    HasF2Factor (altMat Q) 2 := by
  obtain ⟨a, b, c, l, hrep⟩ := hr2
  have hderiv_prod : ∀ (v : Fin n) (x : BitString n),
      deriv1 (fun z => xorSum n (fun i => a i && z i) && xorSum n (fun i => b i && z i)) v x =
      xor (a v && b v)
          (xor (a v && xorSum n (fun i => if i = v then false else b i && x i))
               (b v && xorSum n (fun i => if i = v then false else a i && x i))) := by
    intro v x
    unfold deriv1
    dsimp only
    rw [xorSum_split_at v (fun i => a i && setCoord x v true i)]
    rw [xorSum_split_at v (fun i => b i && setCoord x v true i)]
    rw [xorSum_split_at v (fun i => a i && setCoord x v false i)]
    rw [xorSum_split_at v (fun i => b i && setCoord x v false i)]
    rw [setCoord_self, setCoord_self,
        bool_and_true, bool_and_true, bool_and_false, bool_and_false,
        bool_false_xor, bool_false_xor]
    have ha_rest : xorSum n (fun i => if i = v then false else a i && setCoord x v true i) =
        xorSum n (fun i => if i = v then false else a i && x i) := by
      apply xorSum_congr; intro i
      by_cases hi : i = v
      · simp [hi]
      · simp [hi, setCoord_ne x v i true hi]
    have ha_rest0 : xorSum n (fun i => if i = v then false else a i && setCoord x v false i) =
        xorSum n (fun i => if i = v then false else a i && x i) := by
      apply xorSum_congr; intro i
      by_cases hi : i = v
      · simp [hi]
      · simp [hi, setCoord_ne x v i false hi]
    have hb_rest : xorSum n (fun i => if i = v then false else b i && setCoord x v true i) =
        xorSum n (fun i => if i = v then false else b i && x i) := by
      apply xorSum_congr; intro i
      by_cases hi : i = v
      · simp [hi]
      · simp [hi, setCoord_ne x v i true hi]
    have hb_rest0 : xorSum n (fun i => if i = v then false else b i && setCoord x v false i) =
        xorSum n (fun i => if i = v then false else b i && x i) := by
      apply xorSum_congr; intro i
      by_cases hi : i = v
      · simp [hi]
      · simp [hi, setCoord_ne x v i false hi]
    rw [ha_rest, ha_rest0, hb_rest, hb_rest0]
    generalize a v = av
    generalize b v = bv
    generalize xorSum n (fun i => if i = v then false else a i && x i) = LA
    generalize xorSum n (fun i => if i = v then false else b i && x i) = LB
    cases av <;> cases bv <;> cases LA <;> cases LB <;> rfl
  have halt : ∀ i j : Fin n, altMat Q i j = xor (a i && b j) (b i && a j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [altMat_diag, bool_and_comm (b i) (a i), bool_xor_self]
    · have h2 := evalQuad_secondDeriv Q j i (zeroBit n)
      rw [← h2]
      have h1 : ∀ z, deriv1 (evalQuad Q) i z =
          xor (xor (l i) (a i && b i))
              (xorSum n (fun k =>
                (if k = i then false else xor (a i && b k) (b i && a k)) && z k)) := by
        intro z
        rw [deriv1_congr hrep i z, deriv1_xor, deriv1_linear, hderiv_prod]
        have hsum : xor (a i && xorSum n (fun k => if k = i then false else b k && z k))
                        (b i && xorSum n (fun k => if k = i then false else a k && z k)) =
            xorSum n (fun k => (if k = i then false else xor (a i && b k) (b i && a k)) && z k) := by
          rw [← xorSum_and_left, ← xorSum_and_left, ← xorSum_xor]
          apply xorSum_congr
          intro k
          by_cases hk : k = i
          · simp [hk]
          · simp only [hk, ↓reduceIte, bool_and_xor_right, bool_and_assoc]
        rw [hsum, bool_xor_assoc]
      rw [deriv1_congr h1 j (zeroBit n), deriv1_linear]
      simp [Ne.symm hij]
  let U : F2Matrix n 2 := fun i t => if t.val = 0 then a i else b i
  let V : F2Matrix 2 n := fun t j => if t.val = 0 then b j else a j
  refine ⟨U, V, fun i j => ?_⟩
  rw [halt i j]
  simp [xorSum, U, V]

/-! ## Section 2: Closure Properties of `IsAffine`, `IsQuad`, and `IsRankLe2Quad` -/

theorem isAffine_const {n : Nat} (c : Bool) : IsAffine (fun _ : BitString n => c) := by
  refine ⟨c, fun _ => false, fun _ => ?_⟩
  simp [xorSum_zero]

theorem isAffine_coord {n : Nat} (k : Fin n) : IsAffine (fun x : BitString n => x k) := by
  refine ⟨false, fun i => decide (i = k), fun x => ?_⟩
  dsimp only
  rw [bool_false_xor, xorSum_decide_eq k x]

theorem isAffine_xor {n : Nat} {f g : BitString n → Bool}
    (hf : IsAffine f) (hg : IsAffine g) : IsAffine (fun x => xor (f x) (g x)) := by
  obtain ⟨c1, a1, h1⟩ := hf
  obtain ⟨c2, a2, h2⟩ := hg
  refine ⟨xor c1 c2, fun i => xor (a1 i) (a2 i), fun x => ?_⟩
  dsimp only
  rw [h1 x, h2 x]
  have hlin : xorSum n (fun i => xor (a1 i) (a2 i) && x i) =
      xor (xorSum n (fun i => a1 i && x i)) (xorSum n (fun i => a2 i && x i)) := by
    rw [← xorSum_xor]
    apply xorSum_congr; intro i; exact bool_and_xor_right _ _ _
  rw [hlin]
  exact bool_xor_four_swap _ _ _ _

theorem isAffine_and_const {n : Nat} (k : Bool) {f : BitString n → Bool} (hf : IsAffine f) :
    IsAffine (fun x => k && f x) := by
  obtain ⟨c, a, hca⟩ := hf
  refine ⟨k && c, fun i => k && a i, fun x => ?_⟩
  dsimp only
  rw [hca x, bool_and_xor_left, xorSum_scale_left]

theorem isAffine_xorSum {n k : Nat} (w : Fin k → Bool) (F : Fin k → BitString n → Bool)
    (hF : ∀ r, IsAffine (F r)) :
    IsAffine (fun x => xorSum k (fun r => w r && F r x)) := by
  induction k with
  | zero =>
    simpa [xorSum] using isAffine_const (n := n) false
  | succ k ih =>
    have h1 := ih (fun r => w ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
      (fun r => F ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
      (fun r => hF ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
    have h2 := isAffine_and_const (w ⟨k, Nat.lt_succ_self k⟩) (hF ⟨k, Nat.lt_succ_self k⟩)
    exact isAffine_xor h1 h2

theorem isAffine_comp_affineMap {n' n : Nat} (T : AffineMap n' n)
    {f : BitString n → Bool} (hf : IsAffine f) :
    IsAffine (fun y => f (evalAffine T y)) := by
  obtain ⟨c, a, hca⟩ := hf
  refine ⟨pullbackConst T c a, pullbackLin T a, fun y => ?_⟩
  dsimp only
  rw [hca (evalAffine T y), pullback_affine_eq]

theorem isQuad_of_isAffine {n : Nat} {f : BitString n → Bool} (hf : IsAffine f) : IsQuad f := by
  obtain ⟨c, a, hca⟩ := hf
  refine ⟨⟨c, a, fun _ _ => false⟩, fun x => ?_⟩
  rw [hca x]
  unfold evalQuad
  have hq : xorSum n (fun i => xorSum n (fun j =>
      if i.val < j.val then false && (x i && x j) else false)) = false := by
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
    intro i
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
    intro j
    split <;> simp
  rw [hq, bool_xor_false]

theorem isQuad_const {n : Nat} (c : Bool) : IsQuad (fun _ : BitString n => c) :=
  isQuad_of_isAffine (isAffine_const c)

theorem isQuad_xor {n : Nat} {f g : BitString n → Bool} (hf : IsQuad f) (hg : IsQuad g) :
    IsQuad (fun x => xor (f x) (g x)) := by
  obtain ⟨Q1, h1⟩ := hf
  obtain ⟨Q2, h2⟩ := hg
  refine ⟨⟨xor Q1.const Q2.const, fun i => xor (Q1.lin i) (Q2.lin i),
           fun i j => xor (Q1.quad i j) (Q2.quad i j)⟩, fun x => ?_⟩
  dsimp only
  rw [h1 x, h2 x]
  unfold evalQuad
  dsimp only
  have hl : xorSum n (fun i => xor (Q1.lin i) (Q2.lin i) && x i) =
      xor (xorSum n (fun i => Q1.lin i && x i)) (xorSum n (fun i => Q2.lin i && x i)) := by
    rw [← xorSum_xor]; apply xorSum_congr; intro i; exact bool_and_xor_right _ _ _
  have hq : xorSum n (fun i => xorSum n (fun j =>
        if i.val < j.val then xor (Q1.quad i j) (Q2.quad i j) && (x i && x j) else false)) =
      xor (xorSum n (fun i => xorSum n (fun j => if i.val < j.val then Q1.quad i j && (x i && x j) else false)))
          (xorSum n (fun i => xorSum n (fun j => if i.val < j.val then Q2.quad i j && (x i && x j) else false))) := by
    rw [← xorSum_xor]
    apply xorSum_congr; intro i
    rw [← xorSum_xor]
    apply xorSum_congr; intro j
    split
    · exact bool_and_xor_right _ _ _
    · rfl
  rw [hl, hq]
  generalize Q1.const = c1; generalize Q2.const = c2
  generalize xorSum n (fun i => Q1.lin i && x i) = L1
  generalize xorSum n (fun i => Q2.lin i && x i) = L2
  generalize xorSum n (fun i => xorSum n (fun j => if i.val < j.val then Q1.quad i j && (x i && x j) else false)) = D1
  generalize xorSum n (fun i => xorSum n (fun j => if i.val < j.val then Q2.quad i j && (x i && x j) else false)) = D2
  cases c1 <;> cases c2 <;> cases L1 <;> cases L2 <;> cases D1 <;> cases D2 <;> rfl

theorem isQuad_and_const {n : Nat} (k : Bool) {f : BitString n → Bool} (hf : IsQuad f) :
    IsQuad (fun x => k && f x) := by
  cases k
  · simpa using isQuad_const (n := n) false
  · simpa using hf

theorem isQuad_xorSum {n k : Nat} (w : Fin k → Bool) (F : Fin k → BitString n → Bool)
    (hF : ∀ r, IsQuad (F r)) :
    IsQuad (fun x => xorSum k (fun r => w r && F r x)) := by
  induction k with
  | zero => simpa [xorSum] using isQuad_const (n := n) false
  | succ k ih =>
    have h1 := ih (fun r => w ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
      (fun r => F ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
      (fun r => hF ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
    have h2 := isQuad_and_const (w ⟨k, Nat.lt_succ_self k⟩) (hF ⟨k, Nat.lt_succ_self k⟩)
    exact isQuad_xor h1 h2

/-- Product of two linear forms is a `QuadPoly`. -/
theorem isQuad_lin_mul {n : Nat} (a b : Fin n → Bool) :
    IsQuad (fun x => xorSum n (fun i => a i && x i) && xorSum n (fun j => b j && x j)) := by
  refine ⟨⟨false, fun i => a i && b i, fun i j => xor (a i && b j) (a j && b i)⟩, fun x => ?_⟩
  dsimp only
  unfold evalQuad
  dsimp only
  rw [bool_false_xor]
  have hexp : (xorSum n (fun i => a i && x i) && xorSum n (fun j => b j && x j)) =
      xorSum n (fun i => xorSum n (fun j => (a i && b j) && (x i && x j))) := by
    rw [← xorSum_and_right]
    apply xorSum_congr; intro i
    rw [← xorSum_and_left]
    apply xorSum_congr; intro j
    cases a i <;> cases b j <;> cases x i <;> cases x j <;> rfl
  rw [hexp]
  have hsplit : xorSum n (fun i => xorSum n (fun j => (a i && b j) && (x i && x j))) =
      xor (xorSum n (fun i => xorSum n (fun j => if i = j then (a i && b j) && (x i && x j) else false)))
          (xor (xorSum n (fun i => xorSum n (fun j => if i.val < j.val then (a i && b j) && (x i && x j) else false)))
               (xorSum n (fun i => xorSum n (fun j => if j.val < i.val then (a i && b j) && (x i && x j) else false)))) := by
    rw [← xorSum_xor, ← xorSum_xor]
    apply xorSum_congr; intro i
    rw [← xorSum_xor, ← xorSum_xor]
    apply xorSum_congr; intro j
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hlt : i.val < j.val
      · have hgt : ¬ (j.val < i.val) := by omega
        simp [hij, hlt, hgt]
      · have hgt : j.val < i.val := by
          have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
          omega
        simp [hij, hlt, hgt]
  rw [hsplit]
  have hdiag : xorSum n (fun i => xorSum n (fun j => if i = j then (a i && b j) && (x i && x j) else false)) =
      xorSum n (fun i => (a i && b i) && x i) := by
    apply xorSum_congr; intro i
    have hc : xorSum n (fun j => if i = j then (a i && b j) && (x i && x j) else false) =
        xorSum n (fun j => if j = i then (a i && b i) && x i else false) := by
      apply xorSum_congr; intro j
      by_cases hj : j = i
      · subst hj; simp
      · have hij : i ≠ j := Ne.symm hj
        simp [hj, hij]
    rw [hc]
    exact xorSum_single_true i _
  have hlower : xorSum n (fun i => xorSum n (fun j => if j.val < i.val then (a i && b j) && (x i && x j) else false)) =
      xorSum n (fun i => xorSum n (fun j => if i.val < j.val then (a j && b i) && (x i && x j) else false)) := by
    rw [xorSum_swap]
    apply xorSum_congr; intro i
    apply xorSum_congr; intro j
    split
    · rw [bool_and_comm (x j) (x i)]
    · rfl
  rw [hdiag, hlower]
  congr 1
  rw [← xorSum_xor]
  apply xorSum_congr; intro i
  rw [← xorSum_xor]
  apply xorSum_congr; intro j
  split
  · exact (bool_and_xor_right _ _ _).symm
  · rfl

theorem isQuad_affine_mul {n : Nat} {f g : BitString n → Bool}
    (hf : IsAffine f) (hg : IsAffine g) : IsQuad (fun x => f x && g x) := by
  obtain ⟨c1, a1, h1⟩ := hf
  obtain ⟨c2, a2, h2⟩ := hg
  have heq : (fun x => f x && g x) =
      (fun x => xor (xor (c1 && c2) (xor (c1 && xorSum n (fun j => a2 j && x j))
                                         (c2 && xorSum n (fun i => a1 i && x i))))
                    (xorSum n (fun i => a1 i && x i) && xorSum n (fun j => a2 j && x j))) := by
    funext x
    rw [h1 x, h2 x]
    generalize xorSum n (fun i => a1 i && x i) = L1
    generalize xorSum n (fun j => a2 j && x j) = L2
    cases c1 <;> cases c2 <;> cases L1 <;> cases L2 <;> rfl
  rw [heq]
  apply isQuad_xor
  · apply isQuad_of_isAffine
    apply isAffine_xor (isAffine_const _)
    apply isAffine_xor
    · exact isAffine_and_const c1 ⟨false, a2, fun x => (bool_false_xor _).symm⟩
    · exact isAffine_and_const c2 ⟨false, a1, fun x => (bool_false_xor _).symm⟩
  · exact isQuad_lin_mul a1 a2

theorem isQuad_comp_affineMap {n' n : Nat} (T : AffineMap n' n)
    {f : BitString n → Bool} (hf : IsQuad f) :
    IsQuad (fun y => f (evalAffine T y)) := by
  obtain ⟨Q, hQ⟩ := hf
  have heq : (fun y => f (evalAffine T y)) =
      (fun y => xor (xor Q.const (xorSum n (fun i => Q.lin i && evalAffine T y i)))
                    (xorSum n (fun i => xorSum n (fun j =>
                      if i.val < j.val then Q.quad i j && (evalAffine T y i && evalAffine T y j) else false)))) := by
    funext y
    rw [hQ (evalAffine T y)]
    unfold evalQuad
    rw [bool_xor_assoc]
  rw [heq]
  apply isQuad_xor
  · exact isQuad_of_isAffine (isAffine_comp_affineMap T ⟨Q.const, Q.lin, fun _ => rfl⟩)
  · have hcoord : ∀ i : Fin n, IsAffine (fun y : BitString n' => evalAffine T y i) := fun i =>
      ⟨T.c i, fun j => T.M i j, fun _ => rfl⟩
    have hinner : ∀ i : Fin n,
        IsQuad (fun y => xorSum n (fun j =>
          if i.val < j.val then Q.quad i j && (evalAffine T y i && evalAffine T y j) else false)) := by
      intro i
      have hsum := isQuad_xorSum (fun j => if i.val < j.val then Q.quad i j else false)
        (fun j y => evalAffine T y i && evalAffine T y j)
        (fun j => isQuad_affine_mul (hcoord i) (hcoord j))
      obtain ⟨Qi, hQi⟩ := hsum
      refine ⟨Qi, fun y => ?_⟩
      dsimp only
      rw [← hQi y]
      apply xorSum_congr; intro j
      by_cases hlt : i.val < j.val <;> simp [hlt]
    have houter := isQuad_xorSum (fun _ => true)
      (fun i y => xorSum n (fun j =>
        if i.val < j.val then Q.quad i j && (evalAffine T y i && evalAffine T y j) else false))
      hinner
    obtain ⟨Qo, hQo⟩ := houter
    refine ⟨Qo, fun y => ?_⟩
    dsimp only
    rw [← hQo y]
    apply xorSum_congr; intro i
    exact (bool_true_and _).symm

theorem isQuad_setCoord {n : Nat} {f : BitString n → Bool} (hf : IsQuad f)
    (v : Fin n) (val : Bool) : IsQuad (fun x => f (setCoord x v val)) := by
  let T : AffineMap n n := {
    c := fun i => if i = v then val else false
    M := fun i j => if i = v then false else decide (i = j)
  }
  have hT : ∀ x : BitString n, evalAffine T x = setCoord x v val := by
    intro x; funext i
    unfold evalAffine setCoord
    dsimp only [T]
    by_cases hi : i = v
    · simp [hi, xorSum_zero]
    · simp only [hi, ↓reduceIte, bool_false_xor]
      have hc : xorSum n (fun j => decide (i = j) && x j) =
          xorSum n (fun j => decide (j = i) && x j) := by
        apply xorSum_congr; intro j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      rw [hc, xorSum_decide_eq i x]
  have hcomp := isQuad_comp_affineMap T hf
  obtain ⟨Q, hQ⟩ := hcomp
  refine ⟨Q, fun x => ?_⟩
  dsimp only
  rw [← hT x]
  exact hQ x

theorem isRankLe2Quad_of_isAffine {n : Nat} {f : BitString n → Bool} (hf : IsAffine f) :
    IsRankLe2Quad f := by
  obtain ⟨c, l, hcl⟩ := hf
  refine ⟨fun _ => false, fun _ => false, c, l, fun x => ?_⟩
  rw [hcl x]
  have h0 : xorSum n (fun i => false && x i) = false := by
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero n); intro i; rfl
  rw [h0, bool_false_and, bool_xor_false]

theorem isRankLe2Quad_const {n : Nat} (c : Bool) : IsRankLe2Quad (fun _ : BitString n => c) :=
  isRankLe2Quad_of_isAffine (isAffine_const c)

theorem isRankLe2Quad_xor_affine {n : Nat} {f g : BitString n → Bool}
    (hf : IsRankLe2Quad f) (hg : IsAffine g) :
    IsRankLe2Quad (fun x => xor (f x) (g x)) := by
  obtain ⟨a, b, c1, l1, h1⟩ := hf
  obtain ⟨c2, l2, h2⟩ := hg
  refine ⟨a, b, xor c1 c2, fun i => xor (l1 i) (l2 i), fun x => ?_⟩
  dsimp only
  rw [h1 x, h2 x]
  have hl : xorSum n (fun i => xor (l1 i) (l2 i) && x i) =
      xor (xorSum n (fun i => l1 i && x i)) (xorSum n (fun i => l2 i && x i)) := by
    rw [← xorSum_xor]; apply xorSum_congr; intro i; exact bool_and_xor_right _ _ _
  rw [hl]
  generalize xorSum n (fun i => l1 i && x i) = L1
  generalize xorSum n (fun i => l2 i && x i) = L2
  generalize (xorSum n (fun i => a i && x i) && xorSum n (fun i => b i && x i)) = P
  cases c1 <;> cases c2 <;> cases L1 <;> cases L2 <;> cases P <;> rfl

theorem isRankLe2Quad_of_affine_mul {n : Nat} {f g : BitString n → Bool}
    (hf : IsAffine f) (hg : IsAffine g) :
    IsRankLe2Quad (fun x => f x && g x) := by
  obtain ⟨c1, a1, h1⟩ := hf
  obtain ⟨c2, a2, h2⟩ := hg
  refine ⟨a1, a2, c1 && c2, fun i => xor (c1 && a2 i) (c2 && a1 i), fun x => ?_⟩
  dsimp only
  rw [h1 x, h2 x]
  have hl : xorSum n (fun i => xor (c1 && a2 i) (c2 && a1 i) && x i) =
      xor (c1 && xorSum n (fun i => a2 i && x i))
          (c2 && xorSum n (fun i => a1 i && x i)) := by
    rw [← xorSum_scale_left, ← xorSum_scale_left, ← xorSum_xor]
    apply xorSum_congr; intro i; exact bool_and_xor_right _ _ _
  rw [hl]
  generalize xorSum n (fun i => a1 i && x i) = L1
  generalize xorSum n (fun i => a2 i && x i) = L2
  cases c1 <;> cases c2 <;> cases L1 <;> cases L2 <;> rfl

theorem isRankLe2Quad_and_const {n : Nat} (k : Bool) {f : BitString n → Bool}
    (hf : IsRankLe2Quad f) : IsRankLe2Quad (fun x => k && f x) := by
  cases k
  · simpa using isRankLe2Quad_const (n := n) false
  · simpa using hf

theorem isRankLe2Quad_comp_affineMap {n' n : Nat} (T : AffineMap n' n)
    {f : BitString n → Bool} (hf : IsRankLe2Quad f) :
    IsRankLe2Quad (fun y => f (evalAffine T y)) := by
  obtain ⟨a, b, c, l, hrep⟩ := hf
  have h1 : IsAffine (fun y => xor c (xorSum n (fun i => l i && evalAffine T y i))) :=
    isAffine_comp_affineMap T ⟨c, l, fun _ => rfl⟩
  have h2 : IsAffine (fun y => xorSum n (fun i => a i && evalAffine T y i)) :=
    isAffine_comp_affineMap T ⟨false, a, fun _ => (bool_false_xor _).symm⟩
  have h3 : IsAffine (fun y => xorSum n (fun i => b i && evalAffine T y i)) :=
    isAffine_comp_affineMap T ⟨false, b, fun _ => (bool_false_xor _).symm⟩
  have hmul : IsRankLe2Quad (fun y =>
      xorSum n (fun i => a i && evalAffine T y i) &&
      xorSum n (fun i => b i && evalAffine T y i)) :=
    isRankLe2Quad_of_affine_mul h2 h3
  have hxor := isRankLe2Quad_xor_affine hmul h1
  obtain ⟨a', b', c', l', h'⟩ := hxor
  refine ⟨a', b', c', l', fun y => ?_⟩
  dsimp only
  rw [hrep (evalAffine T y), bool_xor_comm]
  exact h' y

/-! ## Section 3: `F2LinearEquiv`, `F2AffineEquiv`, and Universal Dickson Normal Form -/

/-- Invertible `F_2`-linear bijection on `BitString n`. -/
structure F2LinearEquiv (n : Nat) where
  toFun : BitString n → BitString n
  invFun : BitString n → BitString n
  map_xor : ∀ x y : BitString n, toFun (xorVec x y) = xorVec (toFun x) (toFun y)
  left_inv : ∀ x : BitString n, invFun (toFun x) = x
  right_inv : ∀ x : BitString n, toFun (invFun x) = x

theorem F2LinearEquiv.map_zero {n : Nat} (L : F2LinearEquiv n) :
    L.toFun (zeroBit n) = zeroBit n := by
  have hz : xorVec (zeroBit n) (zeroBit n) = zeroBit n := by funext i; rfl
  have h := L.map_xor (zeroBit n) (zeroBit n)
  rw [hz] at h
  funext i
  have hi := congrFun h i
  dsimp only [xorVec, zeroBit] at hi ⊢
  cases hv : L.toFun (zeroBit n) i <;> rw [hv] at hi <;> cases hi <;> rfl

theorem F2LinearEquiv.toFun_eq_mulVec {n : Nat} (L : F2LinearEquiv n) (x : BitString n) (i : Fin n) :
    L.toFun x i = xorSum n (fun j => L.toFun (unitBit j) i && x j) := by
  let trunc : (k : Nat) → BitString n := fun k t => if t.val < k then x t else false
  have hprefix : ∀ (k : Nat) (hk : k ≤ n),
      L.toFun (trunc k) i =
      xorSum k (fun j => L.toFun (unitBit ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) i &&
                         x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have ht0 : trunc 0 = zeroBit n := by funext t; simp [trunc, zeroBit]
      rw [ht0, L.map_zero]
      rfl
    | succ k ih =>
      intro hk
      let idx : Fin n := ⟨k, hk⟩
      have hstep : trunc (k + 1) = xorVec (trunc k) (if x idx then unitBit idx else zeroBit n) := by
        funext t
        unfold xorVec trunc unitBit zeroBit
        by_cases htk : t.val < k
        · have hne : t ≠ idx := fun e => by have := congrArg Fin.val e; dsimp [idx] at this; omega
          have htk1 : t.val < k + 1 := Nat.lt_succ_of_lt htk
          cases x idx <;> simp [htk, htk1, hne]
        · by_cases hteq : t.val = k
          · have heq : t = idx := Fin.ext hteq
            subst heq
            have hlt1 : k < k + 1 := Nat.lt_succ_self k
            cases hx : x idx <;> simp [idx, htk, hlt1]
          · have hgt : ¬ (t.val < k + 1) := by omega
            have hne : t ≠ idx := fun e => hteq (congrArg Fin.val e)
            cases x idx <;> simp [htk, hgt, hne]
      rw [hstep, L.map_xor]
      change xor (L.toFun (trunc k) i) (L.toFun (if x idx then unitBit idx else zeroBit n) i) =
             xor (xorSum k (fun j => L.toFun (unitBit ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩) i &&
                                     x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩))
                 (L.toFun (unitBit idx) i && x idx)
      rw [ih (Nat.le_of_succ_le hk)]
      congr 1
      cases hx : x idx
      · simp [L.map_zero, zeroBit]
      · simp
  have hfull : trunc n = x := by funext t; simp [trunc, t.isLt]
  have h := hprefix n (Nat.le_refl n)
  rw [hfull] at h
  exact h

def F2LinearEquiv.id (n : Nat) : F2LinearEquiv n where
  toFun := fun x => x
  invFun := fun x => x
  map_xor := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def F2LinearEquiv.comp {n : Nat} (L1 L2 : F2LinearEquiv n) : F2LinearEquiv n where
  toFun := fun x => L1.toFun (L2.toFun x)
  invFun := fun y => L2.invFun (L1.invFun y)
  map_xor := fun x y => by rw [L2.map_xor, L1.map_xor]
  left_inv := fun x => by rw [L1.left_inv, L2.left_inv]
  right_inv := fun y => by rw [L2.right_inv, L1.right_inv]

def F2LinearEquiv.symm {n : Nat} (L : F2LinearEquiv n) : F2LinearEquiv n where
  toFun := L.invFun
  invFun := L.toFun
  map_xor := fun x y => by
    have h : L.toFun (L.invFun (xorVec x y)) = L.toFun (xorVec (L.invFun x) (L.invFun y)) := by
      rw [L.right_inv, L.map_xor, L.right_inv, L.right_inv]
    have h' := congrArg L.invFun h
    rw [L.left_inv, L.left_inv] at h'
    exact h'
  left_inv := L.right_inv
  right_inv := L.left_inv

def F2LinearEquiv.ofPerm {n : Nat} (π : FinPerm n) : F2LinearEquiv n where
  toFun := fun x i => x (π.invFun i)
  invFun := fun y i => y (π.toFun i)
  map_xor := fun _ _ => rfl
  left_inv := fun x => by funext i; dsimp only; rw [π.left_inv]
  right_inv := fun y => by funext i; dsimp only; rw [π.right_inv]

/-- Invertible `F_2`-affine bijection `x ↦ lin(x) ⊕ shift` on `BitString n`. -/
structure F2AffineEquiv (n : Nat) where
  lin : F2LinearEquiv n
  shift : BitString n

def F2AffineEquiv.toFun {n : Nat} (T : F2AffineEquiv n) (x : BitString n) : BitString n :=
  xorVec (T.lin.toFun x) T.shift

def F2AffineEquiv.invFun {n : Nat} (T : F2AffineEquiv n) (y : BitString n) : BitString n :=
  T.lin.invFun (xorVec y T.shift)

theorem F2AffineEquiv.left_inv {n : Nat} (T : F2AffineEquiv n) (x : BitString n) :
    T.invFun (T.toFun x) = x := by
  unfold F2AffineEquiv.invFun F2AffineEquiv.toFun
  have h : xorVec (xorVec (T.lin.toFun x) T.shift) T.shift = T.lin.toFun x := by
    funext i; exact bool_xor_cancel_right _ _
  rw [h, T.lin.left_inv]

theorem F2AffineEquiv.right_inv {n : Nat} (T : F2AffineEquiv n) (y : BitString n) :
    T.toFun (T.invFun y) = y := by
  unfold F2AffineEquiv.invFun F2AffineEquiv.toFun
  rw [T.lin.right_inv]
  funext i
  exact bool_xor_cancel_right _ _

def F2AffineEquiv.id (n : Nat) : F2AffineEquiv n where
  lin := F2LinearEquiv.id n
  shift := zeroBit n

theorem F2AffineEquiv.id_toFun {n : Nat} (x : BitString n) :
    (F2AffineEquiv.id n).toFun x = x := by
  funext i; exact bool_xor_false _

def F2AffineEquiv.ofLinear {n : Nat} (L : F2LinearEquiv n) : F2AffineEquiv n where
  lin := L
  shift := zeroBit n

theorem F2AffineEquiv.ofLinear_toFun {n : Nat} (L : F2LinearEquiv n) (x : BitString n) :
    (F2AffineEquiv.ofLinear L).toFun x = L.toFun x := by
  funext i; exact bool_xor_false _

def F2AffineEquiv.ofShift {n : Nat} (s : BitString n) : F2AffineEquiv n where
  lin := F2LinearEquiv.id n
  shift := s

def F2AffineEquiv.comp {n : Nat} (T1 T2 : F2AffineEquiv n) : F2AffineEquiv n where
  lin := T1.lin.comp T2.lin
  shift := xorVec (T1.lin.toFun T2.shift) T1.shift

theorem F2AffineEquiv.comp_toFun {n : Nat} (T1 T2 : F2AffineEquiv n) (x : BitString n) :
    (T1.comp T2).toFun x = T1.toFun (T2.toFun x) := by
  unfold F2AffineEquiv.toFun F2AffineEquiv.comp F2LinearEquiv.comp
  dsimp only
  rw [T1.lin.map_xor]
  funext i
  exact (bool_xor_assoc _ _ _).symm

def F2AffineEquiv.symm {n : Nat} (T : F2AffineEquiv n) : F2AffineEquiv n where
  lin := T.lin.symm
  shift := T.lin.invFun T.shift

theorem F2AffineEquiv.symm_toFun {n : Nat} (T : F2AffineEquiv n) (y : BitString n) :
    T.symm.toFun y = T.invFun y := by
  unfold F2AffineEquiv.toFun F2AffineEquiv.invFun F2AffineEquiv.symm
  dsimp only
  exact (T.lin.symm.map_xor y T.shift).symm

/-- Every `F2AffineEquiv n` is represented by an `AffineMap n n`. -/
def F2AffineEquiv.toAffineMap {n : Nat} (T : F2AffineEquiv n) : AffineMap n n where
  c := T.shift
  M := fun i j => T.lin.toFun (unitBit j) i

theorem F2AffineEquiv.toFun_eq_evalAffine {n : Nat} (T : F2AffineEquiv n) (x : BitString n) :
    T.toFun x = evalAffine T.toAffineMap x := by
  funext i
  unfold F2AffineEquiv.toFun evalAffine F2AffineEquiv.toAffineMap xorVec
  dsimp only
  rw [T.lin.toFun_eq_mulVec x i, bool_xor_comm]

theorem isAffine_comp_affineEquiv {n : Nat} (T : F2AffineEquiv n) {f : BitString n → Bool}
    (hf : IsAffine f) : IsAffine (fun x => f (T.toFun x)) := by
  have h := isAffine_comp_affineMap T.toAffineMap hf
  obtain ⟨c, a, hca⟩ := h
  refine ⟨c, a, fun x => ?_⟩
  dsimp only
  rw [T.toFun_eq_evalAffine x]
  exact hca x

theorem isQuad_comp_affineEquiv {n : Nat} (T : F2AffineEquiv n) {f : BitString n → Bool}
    (hf : IsQuad f) : IsQuad (fun x => f (T.toFun x)) := by
  have h := isQuad_comp_affineMap T.toAffineMap hf
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q, fun x => ?_⟩
  dsimp only
  rw [T.toFun_eq_evalAffine x]
  exact hQ x

theorem isRankLe2Quad_comp_affineEquiv {n : Nat} (T : F2AffineEquiv n) {f : BitString n → Bool}
    (hf : IsRankLe2Quad f) : IsRankLe2Quad (fun x => f (T.toFun x)) := by
  have h := isRankLe2Quad_comp_affineMap T.toAffineMap hf
  obtain ⟨a, b, c, l, hrep⟩ := h
  refine ⟨a, b, c, l, fun x => ?_⟩
  dsimp only
  rw [T.toFun_eq_evalAffine x]
  exact hrep x

/-- Canonical Dickson normal form on `n` bits:
    `(⨁_{t < r} x_{2t} && x_{2t+1}) ⊕ (if hasTail then x_{2r} else false) ⊕ c`. -/
def evalDickson (n r : Nat) (hasTail : Bool) (c : Bool) (x : BitString n) : Bool :=
  xor c
    (xor (xorSum r (fun t =>
            if h : 2 * t.val + 1 < n then
              x ⟨2 * t.val, by omega⟩ && x ⟨2 * t.val + 1, h⟩
            else false))
         (if h : hasTail = true ∧ 2 * r < n then
            x ⟨2 * r, h.2⟩
          else false))

/-- Drop the first two coordinates of `x : BitString (m + 2)`. -/
def drop2 {m : Nat} (x : BitString (m + 2)) : BitString m :=
  fun k => x ⟨k.val + 2, by omega⟩

/-- Pad `w : BitString m` with two leading `false` bits. -/
def pad00 {m : Nat} (w : BitString m) : BitString (m + 2) :=
  fun t => if h : t.val < 2 then false else w ⟨t.val - 2, by omega⟩

theorem evalDickson_succ_r (m r : Nat) (hasTail c : Bool) (x : BitString (m + 2)) :
    evalDickson (m + 2) (r + 1) hasTail c x =
    xor (x ⟨0, by omega⟩ && x ⟨1, by omega⟩)
        (evalDickson m r hasTail c (drop2 x)) := by
  unfold evalDickson drop2
  rw [xorSum_succ_front r]
  have h0 : (if h : 2 * (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)).val + 1 < m + 2 then
      x ⟨2 * (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)).val, by omega⟩ &&
      x ⟨2 * (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)).val + 1, h⟩
    else false) = (x ⟨0, by omega⟩ && x ⟨1, by omega⟩) := by
    simp
  rw [h0]
  have hrest : xorSum r (fun i =>
      if h : 2 * (i.val + 1) + 1 < m + 2 then
        x ⟨2 * (i.val + 1), by omega⟩ && x ⟨2 * (i.val + 1) + 1, h⟩
      else false) =
      xorSum r (fun t =>
        if h : 2 * t.val + 1 < m then
          x ⟨2 * t.val + 2, by omega⟩ && x ⟨2 * t.val + 1 + 2, by omega⟩
        else false) := by
    apply xorSum_congr; intro t
    by_cases ht : 2 * t.val + 1 < m
    · have ht2 : 2 * (t.val + 1) + 1 < m + 2 := by omega
      simp only [ht, ht2, ↓reduceDIte]
      have ha : (⟨2 * (t.val + 1), by omega⟩ : Fin (m + 2)) = ⟨2 * t.val + 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hb : (⟨2 * (t.val + 1) + 1, ht2⟩ : Fin (m + 2)) = ⟨2 * t.val + 1 + 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [ha, hb]
    · have ht2 : ¬ (2 * (t.val + 1) + 1 < m + 2) := by omega
      simp [ht, ht2]
  rw [hrest]
  have htail : (if h : hasTail = true ∧ 2 * (r + 1) < m + 2 then x ⟨2 * (r + 1), h.2⟩ else false) =
      (if h : hasTail = true ∧ 2 * r < m then x ⟨2 * r + 2, by omega⟩ else false) := by
    by_cases ht : hasTail = true ∧ 2 * r < m
    · have ht2 : hasTail = true ∧ 2 * (r + 1) < m + 2 := ⟨ht.1, by omega⟩
      simp only [ht, ht2]
      exact congrArg x (Fin.ext (by dsimp only; omega))
    · have ht2 : ¬ (hasTail = true ∧ 2 * (r + 1) < m + 2) := fun h => ht ⟨h.1, by omega⟩
      simp [ht, ht2]
  rw [htail]
  generalize (x ⟨0, by omega⟩ && x ⟨1, by omega⟩) = P
  generalize xorSum r (fun t => if h : 2 * t.val + 1 < m then
      x ⟨2 * t.val + 2, by omega⟩ && x ⟨2 * t.val + 1 + 2, by omega⟩ else false) = S
  generalize (if h : hasTail = true ∧ 2 * r < m then x ⟨2 * r + 2, by omega⟩ else false) = T
  cases c <;> cases P <;> cases S <;> cases T <;> rfl

/-- Exact 2-variable expansion of `evalQuad Q y` for `Q : QuadPoly (m + 2)`. -/
theorem evalQuad_split2 {m : Nat} (Q : QuadPoly (m + 2)) (y : BitString (m + 2)) :
    let i0 : Fin (m + 2) := ⟨0, by omega⟩
    let i1 : Fin (m + 2) := ⟨1, by omega⟩
    let L0 : Bool := xorSum m (fun k => Q.quad i0 ⟨k.val + 2, by omega⟩ && drop2 y k)
    let L1 : Bool := xorSum m (fun k => Q.quad i1 ⟨k.val + 2, by omega⟩ && drop2 y k)
    evalQuad Q y =
      xor (Q.quad i0 i1 && (y i0 && y i1))
          (xor (y i0 && xor (Q.lin i0) L0)
               (xor (y i1 && xor (Q.lin i1) L1)
                    (evalQuad Q (pad00 (drop2 y))))) := by
  intro i0 i1 L0 L1
  let y00 : BitString (m + 2) := setCoord (setCoord y i0 false) i1 false
  have h01 : i0 ≠ i1 := by intro e; have := congrArg Fin.val e; dsimp [i0, i1] at this; omega
  have hy00 : y00 = pad00 (drop2 y) := by
    funext t
    dsimp only [y00, i0, i1]
    unfold pad00 drop2 setCoord
    by_cases h0 : t = ⟨0, by omega⟩
    · subst h0; simp
    · by_cases h1 : t = ⟨1, by omega⟩
      · subst h1; simp
      · have hge : ¬ (t.val < 2) := by
          intro hlt
          have hcases : t.val = 0 ∨ t.val = 1 := by omega
          rcases hcases with hv0 | hv1
          · exact h0 (Fin.ext hv0)
          · exact h1 (Fin.ext hv1)
        simp only [h0, h1, hge, ↓reduceIte, ↓reduceDIte]
        exact congrArg y (Fin.ext (by dsimp only; omega))
  have h4 : ∀ (f : BitString (m + 2) → Bool),
      f y = xor ((y i0 && y i1) && deriv1 (deriv1 f i1) i0 y00)
                (xor (y i0 && deriv1 f i0 y00)
                     (xor (y i1 && deriv1 f i1 y00)
                          (f y00))) := by
    intro f
    unfold deriv1
    have hy00_0 : setCoord y00 i0 false = y00 := by
      funext t; dsimp only [y00]; unfold setCoord
      by_cases h1 : t = i1
      · subst h1; simp [Ne.symm h01]
      · by_cases h0 : t = i0
        · subst h0; simp [h1]
        · simp [h0, h1]
    have hy00_1 : setCoord y00 i1 false = y00 := by
      funext t; dsimp only [y00]; unfold setCoord
      by_cases h1 : t = i1
      · subst h1; simp
      · simp [h1]
    have h10_eq : setCoord (setCoord y00 i0 true) i1 false = setCoord y00 i0 true := by
      funext t; dsimp only [y00]; unfold setCoord
      by_cases h1 : t = i1
      · subst h1; simp [Ne.symm h01]
      · simp [h1]
    have h01_eq : setCoord (setCoord y00 i0 false) i1 true = setCoord y00 i1 true := by
      rw [hy00_0]
    have h00_eq : setCoord (setCoord y00 i0 false) i1 false = y00 := by
      rw [hy00_0, hy00_1]
    have hy_eq : setCoord (setCoord y00 i0 (y i0)) i1 (y i1) = y := by
      funext t; dsimp only [y00]; unfold setCoord
      by_cases h1 : t = i1
      · subst h1; simp
      · by_cases h0 : t = i0
        · subst h0; simp [h1]
        · simp [h0, h1]
    rw [h10_eq, h01_eq, h00_eq, hy00_0, hy00_1]
    cases hb0 : y i0 <;> cases hb1 : y i1
    · rw [hb0, hb1, h00_eq] at hy_eq
      rw [← hy_eq]
      simp
    · rw [hb0, hb1, h01_eq] at hy_eq
      rw [← hy_eq]
      generalize f (setCoord y00 i1 true) = A; generalize f y00 = B
      cases A <;> cases B <;> rfl
    · rw [hb0, hb1, h10_eq] at hy_eq
      rw [← hy_eq]
      generalize f (setCoord y00 i0 true) = A; generalize f y00 = B
      cases A <;> cases B <;> rfl
    · rw [hb0, hb1] at hy_eq
      rw [← hy_eq]
      generalize f (setCoord (setCoord y00 i0 true) i1 true) = A
      generalize f (setCoord y00 i0 true) = B
      generalize f (setCoord y00 i1 true) = C
      generalize f y00 = D
      cases A <;> cases B <;> cases C <;> cases D <;> rfl
  rw [h4 (evalQuad Q), evalQuad_secondDeriv, evalQuad_partialDeriv, evalQuad_partialDeriv, hy00]
  have hq01 : altMat Q i1 i0 = Q.quad i0 i1 := by
    unfold altMat; dsimp [i0, i1]
  have hL0 : xorSum (m + 2) (fun k => altMat Q i0 k && pad00 (drop2 y) k) = L0 := by
    rw [xorSum_succ_front (m + 1), xorSum_succ_front m]
    have hp0 : pad00 (drop2 y) ⟨0, by omega⟩ = false := by simp [pad00]
    have hp1 : pad00 (drop2 y) ⟨1, by omega⟩ = false := by simp [pad00]
    rw [hp0, hp1, bool_and_false, bool_and_false, bool_false_xor, bool_false_xor]
    apply xorSum_congr; intro k
    have hlt : i0.val < (⟨k.val + 2, by omega⟩ : Fin (m + 2)).val := by dsimp [i0]; omega
    have hpad : pad00 (drop2 y) ⟨k.val + 2, by omega⟩ = drop2 y k := by
      unfold pad00; simp [show ¬ (k.val + 2 < 2) by omega]
    have hidx : (⟨(⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (m + 1)).val + 1,
        Nat.succ_lt_succ (Nat.succ_lt_succ k.isLt)⟩ : Fin (m + 2)) = ⟨k.val + 2, by omega⟩ :=
      Fin.ext rfl
    rw [hidx, hpad]
    unfold altMat
    simp [hlt]
  have hL1 : xorSum (m + 2) (fun k => altMat Q i1 k && pad00 (drop2 y) k) = L1 := by
    rw [xorSum_succ_front (m + 1), xorSum_succ_front m]
    have hp0 : pad00 (drop2 y) ⟨0, by omega⟩ = false := by simp [pad00]
    have hp1 : pad00 (drop2 y) ⟨1, by omega⟩ = false := by simp [pad00]
    rw [hp0, hp1, bool_and_false, bool_and_false, bool_false_xor, bool_false_xor]
    apply xorSum_congr; intro k
    have hlt : i1.val < (⟨k.val + 2, by omega⟩ : Fin (m + 2)).val := by dsimp [i1]; omega
    have hpad : pad00 (drop2 y) ⟨k.val + 2, by omega⟩ = drop2 y k := by
      unfold pad00; simp [show ¬ (k.val + 2 < 2) by omega]
    have hidx : (⟨(⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (m + 1)).val + 1,
        Nat.succ_lt_succ (Nat.succ_lt_succ k.isLt)⟩ : Fin (m + 2)) = ⟨k.val + 2, by omega⟩ :=
      Fin.ext rfl
    rw [hidx, hpad]
    unfold altMat
    simp [hlt]
  rw [hq01, hL0, hL1, bool_and_comm (y i0 && y i1) (Q.quad i0 i1)]

/-- Lift an `F2AffineEquiv m` to `F2AffineEquiv (m + 2)` acting as identity on coordinates `0, 1`. -/
def liftAffineEquiv2 {m : Nat} (T : F2AffineEquiv m) : F2AffineEquiv (m + 2) where
  lin := {
    toFun := fun z t =>
      if h : t.val < 2 then z t else T.lin.toFun (drop2 z) ⟨t.val - 2, by omega⟩
    invFun := fun z t =>
      if h : t.val < 2 then z t else T.lin.invFun (drop2 z) ⟨t.val - 2, by omega⟩
    map_xor := fun x y => by
      funext t
      by_cases ht : t.val < 2
      · simp [ht, xorVec]
      · simp only [ht, ↓reduceDIte, xorVec]
        have hdrop : drop2 (xorVec x y) = xorVec (drop2 x) (drop2 y) := rfl
        rw [hdrop, T.lin.map_xor]
        rfl
    left_inv := fun z => by
      funext t
      by_cases ht : t.val < 2
      · simp [ht]
      · simp only [ht, ↓reduceDIte]
        have hdrop : drop2 (fun s : Fin (m + 2) =>
            if h : s.val < 2 then z s else T.lin.toFun (drop2 z) ⟨s.val - 2, by omega⟩) =
            T.lin.toFun (drop2 z) := by
          funext k
          unfold drop2
          have hnot : ¬ (k.val + 2 < 2) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg (T.lin.toFun (drop2 z)) (Fin.ext (by dsimp only; omega))
        rw [hdrop, T.lin.left_inv]
        unfold drop2
        exact congrArg z (Fin.ext (by dsimp only; omega))
    right_inv := fun z => by
      funext t
      by_cases ht : t.val < 2
      · simp [ht]
      · simp only [ht, ↓reduceDIte]
        have hdrop : drop2 (fun s : Fin (m + 2) =>
            if h : s.val < 2 then z s else T.lin.invFun (drop2 z) ⟨s.val - 2, by omega⟩) =
            T.lin.invFun (drop2 z) := by
          funext k
          unfold drop2
          have hnot : ¬ (k.val + 2 < 2) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg (T.lin.invFun (drop2 z)) (Fin.ext (by dsimp only; omega))
        rw [hdrop, T.lin.right_inv]
        unfold drop2
        exact congrArg z (Fin.ext (by dsimp only; omega))
  }
  shift := fun t => if h : t.val < 2 then false else T.shift ⟨t.val - 2, by omega⟩

theorem liftAffineEquiv2_coord0 {m : Nat} (T : F2AffineEquiv m) (z : BitString (m + 2)) :
    (liftAffineEquiv2 T).toFun z ⟨0, by omega⟩ = z ⟨0, by omega⟩ := by
  simp [F2AffineEquiv.toFun, liftAffineEquiv2, xorVec]

theorem liftAffineEquiv2_coord1 {m : Nat} (T : F2AffineEquiv m) (z : BitString (m + 2)) :
    (liftAffineEquiv2 T).toFun z ⟨1, by omega⟩ = z ⟨1, by omega⟩ := by
  simp [F2AffineEquiv.toFun, liftAffineEquiv2, xorVec]

theorem liftAffineEquiv2_drop2 {m : Nat} (T : F2AffineEquiv m) (z : BitString (m + 2)) :
    drop2 ((liftAffineEquiv2 T).toFun z) = T.toFun (drop2 z) := by
  funext k
  unfold drop2 F2AffineEquiv.toFun liftAffineEquiv2 xorVec
  dsimp only
  have hnot : ¬ (k.val + 2 < 2) := by omega
  simp only [hnot, ↓reduceDIte]
  have hk : (⟨k.val + 2 - 2, by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
  rw [hk]
  rfl

/-- Universal All-`n` Dickson Normal Form:
    For EVERY `n : Nat` and EVERY `Q : QuadPoly n`, there exist an invertible `F_2`-affine
    transformation `T : F2AffineEquiv n`, a symplectic rank `r` (`2 * r ≤ n`), a linear
    tail flag `hasTail` (`hasTail = true → 2 * r < n`), and a constant `c : Bool` such that
    `∀ x, evalQuad Q (T.toFun x) = evalDickson n r hasTail c x`. -/
theorem dickson_normal_form_universal (n : Nat) : ∀ (Q : QuadPoly n),
    ∃ (T : F2AffineEquiv n) (r : Nat) (hasTail : Bool) (c : Bool),
      2 * r ≤ n ∧ (hasTail = true → 2 * r < n) ∧
      ∀ x : BitString n, evalQuad Q (T.toFun x) = evalDickson n r hasTail c x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Q
    let hasQuadRow : Fin n → Bool := fun i =>
      match findFin n (fun j => decide (i.val < j.val) && Q.quad i j) with
      | some _ => true
      | none => false
    cases hfindI : findFin n hasQuadRow with
    | none =>
      have hnoQuad : ∀ i j : Fin n, i.val < j.val → Q.quad i j = false := by
        intro i j hij
        have hri : hasQuadRow i = false := findFin_none hfindI i
        dsimp only [hasQuadRow] at hri
        cases hfj : findFin n (fun q => decide (i.val < q.val) && Q.quad i q) with
        | some _ => rw [hfj] at hri; cases hri
        | none =>
          have hfalse := findFin_none hfj j
          simp [hij] at hfalse
          exact hfalse
      have haff_eval : ∀ x : BitString n,
          evalQuad Q x = xor Q.const (xorSum n (fun i => Q.lin i && x i)) := by
        intro x
        unfold evalQuad
        have hq0 : xorSum n (fun i => xorSum n (fun j =>
            if i.val < j.val then Q.quad i j && (x i && x j) else false)) = false := by
          refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
          intro i
          refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
          intro j
          by_cases hlt : i.val < j.val
          · simp [hlt, hnoQuad i j hlt]
          · simp [hlt]
        rw [hq0, bool_xor_false]
      cases hfindL : findFin n Q.lin with
      | none =>
        have hlin0 : ∀ i : Fin n, Q.lin i = false := findFin_none hfindL
        refine ⟨F2AffineEquiv.id n, 0, false, Q.const, Nat.zero_le n, (fun h => by cases h), fun x => ?_⟩
        rw [F2AffineEquiv.id_toFun, haff_eval]
        have hs0 : xorSum n (fun i => Q.lin i && x i) = false := by
          refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
          intro i; simp [hlin0 i]
        rw [hs0, bool_xor_false]
        simp [evalDickson, xorSum]
      | some i0 =>
        have hi0_true : Q.lin i0 = true := findFin_some hfindL
        have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i0.val) i0.isLt
        let idx0 : Fin n := ⟨0, hn_pos⟩
        let π := FinPerm.swap idx0 i0
        let Lperm := F2LinearEquiv.ofPerm π
        let a : Fin n → Bool := fun i => Q.lin (π.toFun i)
        have ha0 : a idx0 = true := by
          dsimp only [a, π, FinPerm.swap, swapFin]
          simp [hi0_true]
        let S : F2LinearEquiv n := {
          toFun := fun y k =>
            if k.val = 0 then xor (y k) (xorSum n (fun i => if i.val = 0 then false else a i && y i))
            else y k
          invFun := fun y k =>
            if k.val = 0 then xor (y k) (xorSum n (fun i => if i.val = 0 then false else a i && y i))
            else y k
          map_xor := fun x y => by
            funext k
            by_cases hk : k.val = 0
            · simp only [hk, ↓reduceIte, xorVec]
              have hsum : xorSum n (fun i => if i.val = 0 then false else a i && xor (x i) (y i)) =
                  xor (xorSum n (fun i => if i.val = 0 then false else a i && x i))
                      (xorSum n (fun i => if i.val = 0 then false else a i && y i)) := by
                rw [← xorSum_xor]
                apply xorSum_congr; intro i
                by_cases hi : i.val = 0
                · simp [hi]
                · simp [hi, bool_and_xor_left]
              rw [hsum]
              exact bool_xor_four_swap _ _ _ _
            · simp [hk, xorVec]
          left_inv := fun y => by
            funext k
            by_cases hk : k.val = 0
            · simp only [hk, ↓reduceIte]
              have hsame : xorSum n (fun i => if i.val = 0 then false else
                  a i && (if i.val = 0 then xor (y i) (xorSum n (fun j => if j.val = 0 then false else a j && y j)) else y i)) =
                  xorSum n (fun i => if i.val = 0 then false else a i && y i) := by
                apply xorSum_congr; intro i
                by_cases hi : i.val = 0 <;> simp [hi]
              rw [hsame, bool_xor_cancel_right]
            · simp [hk]
          right_inv := fun y => by
            funext k
            by_cases hk : k.val = 0
            · simp only [hk, ↓reduceIte]
              have hsame : xorSum n (fun i => if i.val = 0 then false else
                  a i && (if i.val = 0 then xor (y i) (xorSum n (fun j => if j.val = 0 then false else a j && y j)) else y i)) =
                  xorSum n (fun i => if i.val = 0 then false else a i && y i) := by
                apply xorSum_congr; intro i
                by_cases hi : i.val = 0 <;> simp [hi]
              rw [hsame, bool_xor_cancel_right]
            · simp [hk]
        }
        let T := F2AffineEquiv.ofLinear (Lperm.comp S)
        refine ⟨T, 0, true, Q.const, Nat.zero_le n, (fun _ => by omega), fun x => ?_⟩
        rw [F2AffineEquiv.ofLinear_toFun, haff_eval]
        have hperm_sum : xorSum n (fun i => Q.lin i && (Lperm.comp S).toFun x i) =
            xorSum n (fun i => a i && S.toFun x i) := by
          have hswap_eq : ∀ f : Fin n → Bool,
              xorSum n (fun i => f (swapFin idx0 i0 i)) = xorSum n f := by
            intro f
            by_cases heq : idx0 = i0
            · subst heq
              apply xorSum_congr; intro i
              unfold swapFin
              by_cases hi : i = idx0 <;> simp [hi]
            · have hdiff : xor (xorSum n (fun i => f (swapFin idx0 i0 i))) (xorSum n f) = false := by
                rw [← xorSum_xor]
                have hcongr : xorSum n (fun i => xor (f (swapFin idx0 i0 i)) (f i)) =
                    xorSum n (fun i => xor (if i = idx0 then xor (f i0) (f idx0) else false)
                                           (if i = i0 then xor (f idx0) (f i0) else false)) := by
                  apply xorSum_congr; intro i
                  unfold swapFin
                  by_cases hi1 : i = idx0
                  · subst hi1; simp [heq]
                  · by_cases hi2 : i = i0
                    · subst hi2; simp [hi1]
                    · simp [hi1, hi2]
                rw [hcongr, xorSum_xor, xorSum_single_true, xorSum_single_true,
                    bool_xor_comm (f i0) (f idx0), bool_xor_self]
              have h := congrArg (fun b => xor b (xorSum n f)) hdiff
              dsimp only at h
              rw [bool_xor_cancel_right, bool_false_xor] at h
              exact h
          have h1 := hswap_eq (fun i => Q.lin i && (Lperm.comp S).toFun x i)
          rw [← h1]
          apply xorSum_congr; intro i
          dsimp only [a, Lperm, F2LinearEquiv.comp, F2LinearEquiv.ofPerm, π, FinPerm.swap]
          rw [swapFin_involutive]
        rw [hperm_sum]
        rw [xorSum_split_at idx0 (fun i => a i && S.toFun x i)]
        rw [ha0, bool_true_and]
        have hS0 : S.toFun x idx0 =
            xor (x idx0) (xorSum n (fun i => if i.val = 0 then false else a i && x i)) := by
          dsimp only [S, idx0]; simp
        have hSrest : xorSum n (fun i => if i = idx0 then false else a i && S.toFun x i) =
            xorSum n (fun i => if i.val = 0 then false else a i && x i) := by
          apply xorSum_congr; intro i
          by_cases hi : i.val = 0
          · have heq : i = idx0 := Fin.ext hi
            subst heq
            simp [idx0]
          · have hne : i ≠ idx0 := fun e => hi (congrArg Fin.val e)
            dsimp only [S]
            simp [hi, hne]
        rw [hS0, hSrest, bool_xor_cancel_right]
        unfold evalDickson
        simp [xorSum, hn_pos, idx0]
    | some i0 =>
      have hri0 : hasQuadRow i0 = true := findFin_some hfindI
      dsimp only [hasQuadRow] at hri0
      cases hfindJ : findFin n (fun j => decide (i0.val < j.val) && Q.quad i0 j) with
      | none => rw [hfindJ] at hri0; cases hri0
      | some j0 =>
        have hboth : (decide (i0.val < j0.val) && Q.quad i0 j0) = true := findFin_some hfindJ
        rw [Bool.and_eq_true] at hboth
        have hij : i0.val < j0.val := of_decide_eq_true hboth.1
        have hqij : Q.quad i0 j0 = true := hboth.2
        have hn2 : 2 ≤ n := by have := j0.isLt; omega
        cases n with
        | zero => omega
        | succ n1 =>
          cases n1 with
          | zero => omega
          | succ m =>
            let idx0 : Fin (m + 2) := ⟨0, by omega⟩
            let idx1 : Fin (m + 2) := ⟨1, by omega⟩
            let π1 := FinPerm.swap idx0 i0
            let j1 := π1.invFun j0
            let π2 := FinPerm.swap idx1 j1
            let π := π1.comp π2
            have hj1_ne0 : j1 ≠ idx0 := by
              intro heq
              have h := congrArg π1.toFun heq
              rw [π1.right_inv] at h
              have h0 : π1.toFun idx0 = i0 := by simp [π1, FinPerm.swap, swapFin]
              rw [h0] at h
              have hval : j0.val = i0.val := congrArg Fin.val h
              omega
            have hπ0 : π.toFun idx0 = i0 := by
              dsimp only [π, FinPerm.comp, π2, FinPerm.swap, swapFin]
              have h01 : idx0 ≠ idx1 := by intro e; have := congrArg Fin.val e; dsimp [idx0, idx1] at this; omega
              simp only [h01, Ne.symm hj1_ne0, ↓reduceIte]
              simp [π1, FinPerm.swap, swapFin]
            have hπ1 : π.toFun idx1 = j0 := by
              dsimp only [π, FinPerm.comp, π2, FinPerm.swap, swapFin]
              simp only [↓reduceIte, j1]
              exact π1.right_inv j0
            let Lperm := F2LinearEquiv.ofPerm π
            have hQ1_quad : IsQuad (fun y => evalQuad Q (Lperm.toFun y)) := by
              obtain ⟨Q1, hQ1⟩ := isQuad_comp_affineEquiv (F2AffineEquiv.ofLinear Lperm) ⟨Q, fun _ => rfl⟩
              refine ⟨Q1, fun y => ?_⟩
              dsimp only
              rw [← F2AffineEquiv.ofLinear_toFun Lperm y]
              exact hQ1 y
            obtain ⟨Q1, hQ1⟩ := hQ1_quad
            dsimp only at hQ1
            have hLperm_set : ∀ (y : BitString (m + 2)) (p : Fin (m + 2)) (b : Bool),
                Lperm.toFun (setCoord y p b) = setCoord (Lperm.toFun y) (π.toFun p) b := by
              intro y p b; funext t
              unfold setCoord Lperm F2LinearEquiv.ofPerm
              dsimp only
              by_cases ht : π.invFun t = p
              · have ht' : t = π.toFun p := by rw [← ht, π.right_inv]
                rw [if_pos ht, if_pos ht']
              · have ht' : t ≠ π.toFun p := fun e => ht (by rw [e, π.left_inv])
                rw [if_neg ht, if_neg ht']
            have hQ1_01 : Q1.quad idx0 idx1 = true := by
              have hsd : deriv1 (deriv1 (evalQuad Q1) idx1) idx0 (zeroBit (m + 2)) = altMat Q1 idx1 idx0 :=
                evalQuad_secondDeriv Q1 idx0 idx1 (zeroBit (m + 2))
              have halt01 : altMat Q1 idx1 idx0 = Q1.quad idx0 idx1 := by
                unfold altMat; dsimp [idx0, idx1]
              rw [← halt01, ← hsd]
              have h1 : ∀ z, deriv1 (evalQuad Q1) idx1 z = deriv1 (evalQuad Q) j0 (Lperm.toFun z) := by
                intro z
                unfold deriv1
                rw [← hQ1, ← hQ1, hLperm_set, hLperm_set, hπ1]
              rw [deriv1_congr h1 idx0 (zeroBit (m + 2))]
              change xor (deriv1 (evalQuad Q) j0 (Lperm.toFun (setCoord (zeroBit (m + 2)) idx0 true)))
                         (deriv1 (evalQuad Q) j0 (Lperm.toFun (setCoord (zeroBit (m + 2)) idx0 false))) = true
              rw [hLperm_set, hLperm_set, hπ0]
              have hsdQ := evalQuad_secondDeriv Q i0 j0 (Lperm.toFun (zeroBit (m + 2)))
              change deriv1 (deriv1 (evalQuad Q) j0) i0 (Lperm.toFun (zeroBit (m + 2))) = true
              rw [hsdQ]
              unfold altMat
              have hnot : ¬ (j0.val < i0.val) := by omega
              simp [hnot, hij, hqij]
            let a0 := Q1.lin idx0
            let a1 := Q1.lin idx1
            let L0 : BitString m → Bool := fun w =>
              xorSum m (fun k => Q1.quad idx0 ⟨k.val + 2, by omega⟩ && w k)
            let L1 : BitString m → Bool := fun w =>
              xorSum m (fun k => Q1.quad idx1 ⟨k.val + 2, by omega⟩ && w k)
            let Φ : F2AffineEquiv (m + 2) := {
              lin := {
                toFun := fun z t =>
                  if t.val = 0 then xor (z t) (L1 (drop2 z))
                  else if t.val = 1 then xor (z t) (L0 (drop2 z))
                  else z t
                invFun := fun z t =>
                  if t.val = 0 then xor (z t) (L1 (drop2 z))
                  else if t.val = 1 then xor (z t) (L0 (drop2 z))
                  else z t
                map_xor := fun x y => by
                  funext t
                  by_cases ht0 : t.val = 0
                  · simp only [ht0, ↓reduceIte, xorVec, L1, drop2]
                    have hl : xorSum m (fun k => Q1.quad idx1 ⟨k.val + 2, by omega⟩ &&
                        xor (x ⟨k.val + 2, by omega⟩) (y ⟨k.val + 2, by omega⟩)) =
                        xor (xorSum m (fun k => Q1.quad idx1 ⟨k.val + 2, by omega⟩ && x ⟨k.val + 2, by omega⟩))
                            (xorSum m (fun k => Q1.quad idx1 ⟨k.val + 2, by omega⟩ && y ⟨k.val + 2, by omega⟩)) :=
                      dotProd_xor_right _ _ _
                    rw [hl]; exact bool_xor_four_swap _ _ _ _
                  · by_cases ht1 : t.val = 1
                    · simp only [ht1, ↓reduceIte, xorVec, L0, drop2]
                      have hl : xorSum m (fun k => Q1.quad idx0 ⟨k.val + 2, by omega⟩ &&
                          xor (x ⟨k.val + 2, by omega⟩) (y ⟨k.val + 2, by omega⟩)) =
                          xor (xorSum m (fun k => Q1.quad idx0 ⟨k.val + 2, by omega⟩ && x ⟨k.val + 2, by omega⟩))
                              (xorSum m (fun k => Q1.quad idx0 ⟨k.val + 2, by omega⟩ && y ⟨k.val + 2, by omega⟩)) :=
                        dotProd_xor_right _ _ _
                      rw [hl]; exact bool_xor_four_swap _ _ _ _
                    · simp [ht0, ht1, xorVec]
                left_inv := fun z => by
                  funext t
                  dsimp only
                  have hdrop : drop2 (fun s : Fin (m + 2) =>
                      if s.val = 0 then xor (z s) (L1 (drop2 z))
                      else if s.val = 1 then xor (z s) (L0 (drop2 z))
                      else z s) = drop2 z := by
                    funext k; unfold drop2; simp
                  by_cases ht0 : t.val = 0
                  · rw [if_pos ht0, if_pos ht0, hdrop, bool_xor_cancel_right]
                  · by_cases ht1 : t.val = 1
                    · rw [if_neg ht0, if_pos ht1, if_neg ht0, if_pos ht1, hdrop, bool_xor_cancel_right]
                    · rw [if_neg ht0, if_neg ht1, if_neg ht0, if_neg ht1]
                right_inv := fun z => by
                  funext t
                  dsimp only
                  have hdrop : drop2 (fun s : Fin (m + 2) =>
                      if s.val = 0 then xor (z s) (L1 (drop2 z))
                      else if s.val = 1 then xor (z s) (L0 (drop2 z))
                      else z s) = drop2 z := by
                    funext k; unfold drop2; simp
                  by_cases ht0 : t.val = 0
                  · rw [if_pos ht0, if_pos ht0, hdrop, bool_xor_cancel_right]
                  · by_cases ht1 : t.val = 1
                    · rw [if_neg ht0, if_pos ht1, if_neg ht0, if_pos ht1, hdrop, bool_xor_cancel_right]
                    · rw [if_neg ht0, if_neg ht1, if_neg ht0, if_neg ht1]
              }
              shift := fun t => if t.val = 0 then a1 else if t.val = 1 then a0 else false
            }
            have hΦ_eval : ∀ z : BitString (m + 2),
                evalQuad Q1 (Φ.toFun z) =
                  xor (z idx0 && z idx1)
                      (xor (xor a0 (L0 (drop2 z)) && xor a1 (L1 (drop2 z)))
                           (evalQuad Q1 (pad00 (drop2 z)))) := by
              intro z
              rw [evalQuad_split2 Q1 (Φ.toFun z), hQ1_01, bool_true_and]
              have hdrop : drop2 (Φ.toFun z) = drop2 z := by
                funext k; unfold drop2 F2AffineEquiv.toFun xorVec; dsimp only [Φ]; simp
              have h0 : Φ.toFun z idx0 = xor (z idx0) (xor a1 (L1 (drop2 z))) := by
                unfold F2AffineEquiv.toFun xorVec; dsimp only [Φ, idx0]
                simp only [↓reduceIte]
                generalize z ⟨0, by omega⟩ = z0; generalize L1 (drop2 z) = l1
                cases z0 <;> cases l1 <;> cases a1 <;> rfl
              have h1 : Φ.toFun z idx1 = xor (z idx1) (xor a0 (L0 (drop2 z))) := by
                unfold F2AffineEquiv.toFun xorVec; dsimp only [Φ, idx1]
                simp only [Nat.one_ne_zero, ↓reduceIte]
                generalize z ⟨1, by omega⟩ = z1; generalize L0 (drop2 z) = l0
                cases z1 <;> cases l0 <;> cases a0 <;> rfl
              rw [hdrop, h0, h1]
              change xor ((xor (z idx0) (xor a1 (L1 (drop2 z)))) && (xor (z idx1) (xor a0 (L0 (drop2 z)))))
                         (xor ((xor (z idx0) (xor a1 (L1 (drop2 z)))) && xor a0 (L0 (drop2 z)))
                              (xor ((xor (z idx1) (xor a0 (L0 (drop2 z)))) && xor a1 (L1 (drop2 z)))
                                   (evalQuad Q1 (pad00 (drop2 z))))) = _
              generalize z idx0 = z0
              generalize z idx1 = z1
              generalize xor a0 (L0 (drop2 z)) = A
              generalize xor a1 (L1 (drop2 z)) = B
              generalize evalQuad Q1 (pad00 (drop2 z)) = R
              cases z0 <;> cases z1 <;> cases A <;> cases B <;> cases R <;> rfl
            have hrest_quad : IsQuad (fun w : BitString m =>
                xor (xor a0 (L0 w) && xor a1 (L1 w)) (evalQuad Q1 (pad00 w))) := by
              apply isQuad_xor
              · exact isQuad_affine_mul
                  ⟨a0, fun k => Q1.quad idx0 ⟨k.val + 2, by omega⟩, fun _ => rfl⟩
                  ⟨a1, fun k => Q1.quad idx1 ⟨k.val + 2, by omega⟩, fun _ => rfl⟩
              · let Tpad : AffineMap m (m + 2) := {
                  c := fun _ => false
                  M := fun t k => if h : t.val < 2 then false else decide (t.val - 2 = k.val)
                }
                have hTpad : ∀ w : BitString m, evalAffine Tpad w = pad00 w := by
                  intro w; funext t
                  unfold evalAffine pad00; dsimp only [Tpad]
                  rw [bool_false_xor]
                  by_cases ht : t.val < 2
                  · simp [ht, xorSum_zero]
                  · simp only [ht, ↓reduceDIte]
                    let k0 : Fin m := ⟨t.val - 2, by omega⟩
                    have hc : xorSum m (fun k => decide (t.val - 2 = k.val) && w k) =
                        xorSum m (fun k => decide (k = k0) && w k) := by
                      apply xorSum_congr; intro k
                      by_cases hk : k = k0
                      · subst hk; simp [k0]
                      · have hne : t.val - 2 ≠ k.val := fun e => hk (Fin.ext e.symm)
                        simp [hk, hne]
                    rw [hc, xorSum_decide_eq k0 w]
                obtain ⟨Qr, hQr⟩ := isQuad_comp_affineMap Tpad ⟨Q1, fun _ => rfl⟩
                refine ⟨Qr, fun w => ?_⟩
                dsimp only
                rw [← hTpad w]
                exact hQr w
            obtain ⟨Qrest, hQrest⟩ := hrest_quad
            dsimp only at hQrest
            obtain ⟨Trest, r', hasTail, c, hr', htail', hDick⟩ := ih m (by omega) Qrest
            let Tlift := liftAffineEquiv2 Trest
            let Tfinal := (F2AffineEquiv.ofLinear Lperm).comp (Φ.comp Tlift)
            refine ⟨Tfinal, r' + 1, hasTail, c, by omega, (fun ht => by have := htail' ht; omega), fun x => ?_⟩
            rw [F2AffineEquiv.comp_toFun, F2AffineEquiv.comp_toFun, F2AffineEquiv.ofLinear_toFun]
            rw [hQ1, hΦ_eval]
            rw [liftAffineEquiv2_coord0, liftAffineEquiv2_coord1, liftAffineEquiv2_drop2]
            rw [hQrest (Trest.toFun (drop2 x)), hDick (drop2 x)]
            exact (evalDickson_succ_r m r' hasTail c x).symm

/-- Mathematical witness explaining why `F2AffineEquiv` (rather than purely linear `F2LinearEquiv`)
    is necessary for `dickson_normal_form_universal`: `Q(x_0, x_1) = x_0 x_1 ⊕ x_0 ⊕ x_1` has
    weight 3 and `Q(0, 0) = 0`, so no purely linear bijection fixing `(0, 0)` transforms it
    into any `evalDickson 2 r hasTail c`. -/
theorem dickson_counterexample_pure_linear :
    let Q : QuadPoly 2 := {
      const := false
      lin := fun _ => true
      quad := fun _ _ => true
    }
    ¬ ∃ (L : F2LinearEquiv 2) (r : Nat) (hasTail c : Bool),
        2 * r ≤ 2 ∧ (hasTail = true → 2 * r < 2) ∧
        ∀ x : BitString 2, evalQuad Q (L.toFun x) = evalDickson 2 r hasTail c x := by
  intro Q
  rintro ⟨L, r, hasTail, c, hr, htail, hEq⟩
  have h0 : evalQuad Q (L.toFun (zeroBit 2)) = false := by
    rw [L.map_zero, evalQuad_zero]
  have hc : c = false := by
    have h := hEq (zeroBit 2)
    rw [h0] at h
    unfold evalDickson zeroBit at h
    have hs : xorSum r (fun t => if h : 2 * t.val + 1 < 2 then false && false else false) = false := by
      refine Eq.trans (xorSum_congr ?_) (xorSum_zero r); intro t; split <;> rfl
    have ht : (if h : hasTail = true ∧ 2 * r < 2 then false else false) = false := by
      split <;> rfl
    rw [hs, ht, bool_xor_false, bool_xor_false] at h
    exact h.symm
  subst hc
  have hQ_zero_iff : ∀ y : BitString 2, evalQuad Q y = false → y = zeroBit 2 := by
    intro y hy
    unfold evalQuad at hy
    simp only [Q, xorSum] at hy
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp [hy0, hy1] at hy
    funext i
    have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
    rcases hi with h0' | h1'
    · have : i = 0 := Fin.ext h0'; rw [this, hy0]; rfl
    · have : i = 1 := Fin.ext h1'; rw [this, hy1]; rfl
  have hD_zero_iff : ∀ x : BitString 2, evalDickson 2 r hasTail false x = false → x = zeroBit 2 := by
    intro x hx
    rw [← hEq x] at hx
    have hLx := hQ_zero_iff (L.toFun x) hx
    have hinv := congrArg L.invFun hLx
    rw [L.left_inv] at hinv
    have hL0 := congrArg L.invFun L.map_zero
    rw [L.left_inv] at hL0
    rw [hinv, ← hL0]
  have hr_cases : r = 0 ∨ r = 1 := by omega
  rcases hr_cases with rfl | rfl
  · cases hasTail
    · have h1 := hD_zero_iff (unitBit ⟨0, by omega⟩) (by simp [evalDickson, xorSum])
      have h10 := congrFun h1 ⟨0, by omega⟩
      simp [unitBit, zeroBit] at h10
    · have h1 := hD_zero_iff (unitBit ⟨1, by omega⟩) (by simp [evalDickson, xorSum, unitBit])
      have h11 := congrFun h1 ⟨1, by omega⟩
      simp [unitBit, zeroBit] at h11
  · cases hasTail
    · have h1 := hD_zero_iff (unitBit ⟨0, by omega⟩) (by simp [evalDickson, xorSum, unitBit])
      have h10 := congrFun h1 ⟨0, by omega⟩
      simp [unitBit, zeroBit] at h10
    · have hlt := htail rfl
      omega

/-! ## Section 4: Universal All-`n` Quadratic Product Rigidity -/

/-- Helper 1: If `2 ≤ n`, `B` is quadratic, and `(x_0 && x_1) && B x` is quadratic, then
    `((x_0 && x_1) && B x) = (k && (x_0 && x_1))` for a constant `k : Bool`. -/
theorem and_x0x1_isQuad_const {n : Nat} (hn : 2 ≤ n) (B : BitString n → Bool)
    (hB : IsQuad B) (hProd : IsQuad (fun x => (x ⟨0, by omega⟩ && x ⟨1, by omega⟩) && B x)) :
    ∃ k : Bool, ∀ x : BitString n,
      ((x ⟨0, by omega⟩ && x ⟨1, by omega⟩) && B x) =
      (k && (x ⟨0, by omega⟩ && x ⟨1, by omega⟩)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let H : BitString n → Bool := fun x => B (setCoord (setCoord x i0 true) i1 true)
  have hH_quad : IsQuad H := isQuad_setCoord (isQuad_setCoord hB i1 true) i0 true
  obtain ⟨QH, hQH⟩ := hH_quad
  have hProd_eq : ∀ x : BitString n, ((x i0 && x i1) && B x) = ((x i0 && x i1) && H x) := by
    intro x
    cases h0 : x i0 <;> cases h1 : x i1
    · simp
    · simp
    · simp
    · simp only [Bool.true_and, H]
      congr 1
      funext t
      unfold setCoord
      by_cases ht1 : t = i1
      · subst ht1; simp [h1]
      · by_cases ht0 : t = i0
        · subst ht0; simp [h0]
        · simp [ht0, ht1]
  have hH_indep0 : ∀ x b, H (setCoord x i0 b) = H x := by
    intro x b
    dsimp only [H]
    rw [setCoord_idem]
  have hH_indep1 : ∀ x b, H (setCoord x i1 b) = H x := by
    intro x b
    dsimp only [H]
    congr 1; funext t; unfold setCoord
    by_cases ht1 : t = i1
    · subst ht1; simp
    · by_cases ht0 : t = i0
      · subst ht0; simp [ht1]
      · simp [ht0, ht1]
  have hlin_ge2 : ∀ a : Fin n, 2 ≤ a.val → QH.lin a = false := by
    intro a ha
    have htd := quad_third_deriv_zero hProd a i1 i0 (zeroBit n)
    have hcomp : deriv1 (deriv1 (deriv1 (fun x => (x i0 && x i1) && B x) i0) i1) a (zeroBit n) =
        QH.lin a := by
      have h01 : i0 ≠ i1 := fun e => by have := congrArg Fin.val e; dsimp [i0, i1] at this; omega
      have hstep1 : ∀ z, deriv1 (fun x => (x i0 && x i1) && B x) i0 z = (z i1 && H z) := by
        intro z
        unfold deriv1
        dsimp only
        rw [hProd_eq, hProd_eq, setCoord_self, setCoord_self,
            setCoord_ne z i0 i1 true (Ne.symm h01), setCoord_ne z i0 i1 false (Ne.symm h01),
            hH_indep0, hH_indep0]
        simp
      have hstep2 : ∀ z, deriv1 (deriv1 (fun x => (x i0 && x i1) && B x) i0) i1 z = H z := by
        intro z
        rw [deriv1_congr hstep1 i1 z]
        unfold deriv1
        dsimp only
        rw [setCoord_self, setCoord_self, hH_indep1, hH_indep1]
        simp
      rw [deriv1_congr hstep2 a (zeroBit n)]
      unfold deriv1
      rw [hQH, hQH]
      have hs1 : setCoord (zeroBit n) a true = unitBit a := by
        funext t; unfold setCoord unitBit zeroBit; by_cases ht : t = a <;> simp [ht]
      have hs0 : setCoord (zeroBit n) a false = zeroBit n := by
        funext t; unfold setCoord zeroBit; by_cases ht : t = a <;> simp [ht]
      rw [hs1, hs0, evalQuad_unit, evalQuad_zero, bool_xor_comm QH.const (QH.lin a), bool_xor_cancel_right]
    rw [hcomp] at htd
    exact htd
  have hquad_ge2 : ∀ a b : Fin n, 2 ≤ a.val → a.val < b.val → QH.quad a b = false := by
    intro a b ha hab
    have htd := quad_third_deriv_zero hProd b a i1 (unitBit i0)
    have h01 : i0 ≠ i1 := fun e => by have := congrArg Fin.val e; dsimp [i0, i1] at this; omega
    have hstep1 : ∀ z, z i0 = true → deriv1 (fun x => (x i0 && x i1) && B x) i1 z = H z := by
      intro z hz0
      unfold deriv1
      dsimp only
      rw [hProd_eq, hProd_eq, setCoord_self, setCoord_self,
          setCoord_ne z i1 i0 true h01, setCoord_ne z i1 i0 false h01,
          hz0, hH_indep1, hH_indep1]
      simp
    have ha0 : a ≠ i0 := fun e => by have := congrArg Fin.val e; dsimp [i0] at this; omega
    have hb0 : b ≠ i0 := fun e => by have := congrArg Fin.val e; dsimp [i0] at this; omega
    have hstep2 : ∀ z, z i0 = true →
        deriv1 (deriv1 (fun x => (x i0 && x i1) && B x) i1) a z = deriv1 H a z := by
      intro z hz0
      change xor (deriv1 (fun x => (x i0 && x i1) && B x) i1 (setCoord z a true))
                 (deriv1 (fun x => (x i0 && x i1) && B x) i1 (setCoord z a false)) =
             xor (H (setCoord z a true)) (H (setCoord z a false))
      rw [hstep1 (setCoord z a true) (by rw [setCoord_ne z a i0 true (Ne.symm ha0), hz0])]
      rw [hstep1 (setCoord z a false) (by rw [setCoord_ne z a i0 false (Ne.symm ha0), hz0])]
    have hstep3 : deriv1 (deriv1 (deriv1 (fun x => (x i0 && x i1) && B x) i1) a) b (unitBit i0) =
        deriv1 (deriv1 H a) b (unitBit i0) := by
      change xor (deriv1 (deriv1 (fun x => (x i0 && x i1) && B x) i1) a (setCoord (unitBit i0) b true))
                 (deriv1 (deriv1 (fun x => (x i0 && x i1) && B x) i1) a (setCoord (unitBit i0) b false)) =
             xor (deriv1 H a (setCoord (unitBit i0) b true))
                 (deriv1 H a (setCoord (unitBit i0) b false))
      rw [hstep2 (setCoord (unitBit i0) b true) (by rw [setCoord_ne _ b i0 true (Ne.symm hb0)]; simp [unitBit])]
      rw [hstep2 (setCoord (unitBit i0) b false) (by rw [setCoord_ne _ b i0 false (Ne.symm hb0)]; simp [unitBit])]
    rw [hstep3] at htd
    have hsd : deriv1 (deriv1 H a) b (unitBit i0) = altMat QH a b := by
      have h1 : ∀ z, deriv1 H a z = deriv1 (evalQuad QH) a z := fun z => deriv1_congr hQH a z
      rw [deriv1_congr h1 b (unitBit i0), evalQuad_secondDeriv]
    rw [hsd] at htd
    unfold altMat at htd
    simp [hab] at htd
    exact htd
  have hlin0 : QH.lin i0 = false := by
    have h := deriv1_indep H i0 hH_indep0 (zeroBit n)
    rw [deriv1_congr hQH i0 (zeroBit n), evalQuad_partialDeriv] at h
    have hs0 : xorSum n (fun k => altMat QH i0 k && zeroBit n k) = false := by
      refine Eq.trans (xorSum_congr ?_) (xorSum_zero n); intro k; exact bool_and_false _
    rw [hs0, bool_xor_false] at h
    exact h
  have hlin1 : QH.lin i1 = false := by
    have h := deriv1_indep H i1 hH_indep1 (zeroBit n)
    rw [deriv1_congr hQH i1 (zeroBit n), evalQuad_partialDeriv] at h
    have hs0 : xorSum n (fun k => altMat QH i1 k && zeroBit n k) = false := by
      refine Eq.trans (xorSum_congr ?_) (xorSum_zero n); intro k; exact bool_and_false _
    rw [hs0, bool_xor_false] at h
    exact h
  have hquad0 : ∀ j : Fin n, i0.val < j.val → QH.quad i0 j = false := by
    intro j hj
    have h := deriv1_indep H i0 hH_indep0 (unitBit j)
    rw [deriv1_congr hQH i0 (unitBit j), evalQuad_partialDeriv, hlin0, bool_false_xor] at h
    have hu : xorSum n (fun k => altMat QH i0 k && unitBit j k) = altMat QH i0 j := by
      have hc : xorSum n (fun k => altMat QH i0 k && unitBit j k) =
          xorSum n (fun k => decide (k = j) && altMat QH i0 k) := by
        apply xorSum_congr; intro k; exact bool_and_comm _ _
      rw [hc]; exact xorSum_decide_eq j (altMat QH i0)
    rw [hu] at h
    unfold altMat at h
    simp [hj] at h
    exact h
  have hquad1 : ∀ j : Fin n, i1.val < j.val → QH.quad i1 j = false := by
    intro j hj
    have h := deriv1_indep H i1 hH_indep1 (unitBit j)
    rw [deriv1_congr hQH i1 (unitBit j), evalQuad_partialDeriv, hlin1, bool_false_xor] at h
    have hu : xorSum n (fun k => altMat QH i1 k && unitBit j k) = altMat QH i1 j := by
      have hc : xorSum n (fun k => altMat QH i1 k && unitBit j k) =
          xorSum n (fun k => decide (k = j) && altMat QH i1 k) := by
        apply xorSum_congr; intro k; exact bool_and_comm _ _
      rw [hc]; exact xorSum_decide_eq j (altMat QH i1)
    rw [hu] at h
    unfold altMat at h
    simp [hj] at h
    exact h
  refine ⟨QH.const, fun x => ?_⟩
  rw [hProd_eq x, hQH x]
  have hconst : evalQuad QH x = QH.const := by
    unfold evalQuad
    have hl : xorSum n (fun i => QH.lin i && x i) = false := by
      refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
      intro i
      by_cases hi0 : i.val = 0
      · have : i = i0 := Fin.ext hi0; rw [this, hlin0]; rfl
      · by_cases hi1 : i.val = 1
        · have : i = i1 := Fin.ext hi1; rw [this, hlin1]; rfl
        · rw [hlin_ge2 i (by omega)]; rfl
    have hq : xorSum n (fun i => xorSum n (fun j =>
        if i.val < j.val then QH.quad i j && (x i && x j) else false)) = false := by
      refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
      intro i
      refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
      intro j
      by_cases hlt : i.val < j.val
      · simp only [hlt, ↓reduceIte]
        by_cases hi0 : i.val = 0
        · have : i = i0 := Fin.ext hi0; rw [this, hquad0 j (by rw [← this]; exact hlt)]; rfl
        · by_cases hi1 : i.val = 1
          · have : i = i1 := Fin.ext hi1; rw [this, hquad1 j (by rw [← this]; exact hlt)]; rfl
          · rw [hquad_ge2 i j (by omega) hlt]; rfl
      · simp [hlt]
    rw [hl, hq, bool_xor_false, bool_xor_false]
  rw [hconst, bool_and_comm]

/-- Helper 2: Classification of affine functions `L` on `m` bits whose product with a
    Dickson normal form `evalDickson m r' hasTail c` (`r' ≥ 1`) is affine. -/
theorem affine_mul_dickson_is_affine {m r' : Nat} (hr' : 1 ≤ r') (h2r : 2 * r' ≤ m)
    (hasTail c : Bool) (htail : hasTail = true → 2 * r' < m)
    (L : BitString m → Bool) (hL : IsAffine L)
    (hAff : IsAffine (fun w => L w && evalDickson m r' hasTail c w)) :
    (r' = 1 ∧ hasTail = false ∧ c = true → ∀ w, (L w && evalDickson m r' hasTail c w) = L w) ∧
    (¬ (r' = 1 ∧ hasTail = false ∧ c = true) → ∀ w, (L w && evalDickson m r' hasTail c w) = false) := by
  have hm2 : 2 ≤ m := by omega
  cases m with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero => omega
    | succ m2 =>
      cases r' with
      | zero => omega
      | succ r'' =>
        let i0 : Fin (m2 + 2) := ⟨0, by omega⟩
        let i1 : Fin (m2 + 2) := ⟨1, by omega⟩
        obtain ⟨cL, aL, hLa⟩ := hL
        let L' : BitString m2 → Bool := fun u =>
          xor cL (xorSum m2 (fun k => aL ⟨k.val + 2, by omega⟩ && u k))
        have hL_split : ∀ w : BitString (m2 + 2),
            L w = xor (aL i0 && w i0) (xor (aL i1 && w i1) (L' (drop2 w))) := by
          intro w
          rw [hLa w, xorSum_succ_front (m2 + 1), xorSum_succ_front m2]
          dsimp only [L', drop2, i0, i1]
          have hsum_eq : xorSum m2 (fun i => aL ⟨(⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m2 + 1)).val + 1,
                Nat.succ_lt_succ (Nat.succ_lt_succ i.isLt)⟩ &&
              w ⟨(⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m2 + 1)).val + 1,
                Nat.succ_lt_succ (Nat.succ_lt_succ i.isLt)⟩) =
              xorSum m2 (fun k => aL ⟨k.val + 2, by omega⟩ && w ⟨k.val + 2, by omega⟩) := by
            apply xorSum_congr; intro k
            have hk : (⟨(⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (m2 + 1)).val + 1,
                Nat.succ_lt_succ (Nat.succ_lt_succ k.isLt)⟩ : Fin (m2 + 2)) = ⟨k.val + 2, by omega⟩ :=
              Fin.ext rfl
            rw [hk]
          rw [hsum_eq]
          generalize (aL ⟨0, by omega⟩ && w ⟨0, by omega⟩) = A
          generalize (aL ⟨1, by omega⟩ && w ⟨1, by omega⟩) = B
          generalize xorSum m2 (fun k => aL ⟨k.val + 2, by omega⟩ && w ⟨k.val + 2, by omega⟩) = S
          cases cL <;> cases A <;> cases B <;> cases S <;> rfl
        let D'' : BitString m2 → Bool := evalDickson m2 r'' hasTail c
        have hD_split : ∀ w : BitString (m2 + 2),
            evalDickson (m2 + 2) (r'' + 1) hasTail c w =
            xor (w i0 && w i1) (D'' (drop2 w)) :=
          fun w => evalDickson_succ_r m2 r'' hasTail c w
        have hL'_const : ∀ u : BitString m2, L' u = xor (aL i0) (aL i1) := by
          intro u
          have h0 := deriv1_deriv1_affine hAff i0 i1 (pad00 u)
          unfold deriv1 at h0
          dsimp only at h0
          have hdrop_set : ∀ (b0 b1 : Bool),
              drop2 (setCoord (setCoord (pad00 u) i0 b0) i1 b1) = u := by
            intro b0 b1; funext k; unfold drop2 setCoord pad00
            have hk0 : (⟨k.val + 2, by omega⟩ : Fin (m2 + 2)) ≠ i0 := by
              intro e; have := congrArg Fin.val e; dsimp [i0] at this; omega
            have hk1 : (⟨k.val + 2, by omega⟩ : Fin (m2 + 2)) ≠ i1 := by
              intro e; have := congrArg Fin.val e; dsimp [i1] at this; omega
            have hnot : ¬ (k.val + 2 < 2) := by omega
            simp only [hk0, hk1, hnot, ↓reduceIte, ↓reduceDIte]
            exact congrArg u (Fin.ext (by dsimp only; omega))
          have h01 : i0 ≠ i1 := by intro e; have := congrArg Fin.val e; dsimp [i0, i1] at this; omega
          have hEval : ∀ b0 b1 : Bool,
              let w := setCoord (setCoord (pad00 u) i0 b0) i1 b1
              (L w && evalDickson (m2 + 2) (r'' + 1) hasTail c w) =
              (xor (aL i0 && b0) (xor (aL i1 && b1) (L' u)) && xor (b0 && b1) (D'' u)) := by
            intro b0 b1 w
            rw [hL_split w, hD_split w, hdrop_set b0 b1]
            have hw0 : w i0 = b0 := by dsimp only [w]; rw [setCoord_ne _ i1 i0 b1 h01, setCoord_self]
            have hw1 : w i1 = b1 := by dsimp only [w]; rw [setCoord_self]
            rw [hw0, hw1]
          have h11 := hEval true true
          have h10 := hEval true false
          have h01' := hEval false true
          have h00 := hEval false false
          dsimp only at h11 h10 h01' h00
          rw [h11, h10, h01', h00] at h0
          generalize aL i0 = A at h0 ⊢
          generalize aL i1 = B at h0 ⊢
          generalize L' u = P at h0 ⊢
          generalize D'' u = Q at h0 ⊢
          cases A <;> cases B <;> cases P <;> cases Q <;> simp at h0 ⊢
        have hLD_eq : ∀ w : BitString (m2 + 2),
            (L w && evalDickson (m2 + 2) (r'' + 1) hasTail c w) = (L w && D'' (drop2 w)) := by
          intro w
          rw [hL_split w, hD_split w, hL'_const (drop2 w)]
          generalize aL i0 = A; generalize aL i1 = B
          generalize w i0 = w0; generalize w i1 = w1; generalize D'' (drop2 w) = Q
          cases A <;> cases B <;> cases w0 <;> cases w1 <;> cases Q <;> rfl
        by_cases ha_zero : aL i0 = false ∧ aL i1 = false
        · have hL0 : ∀ w, L w = false := by
            intro w
            rw [hL_split w, hL'_const, ha_zero.1, ha_zero.2]
            rfl
          constructor
          · intro _ w; rw [hL0 w]; rfl
          · intro _ w; rw [hL0 w]; rfl
        · have hD''_const : ∃ k : Bool, ∀ u : BitString m2, D'' u = k := by
            by_cases ha0 : aL i0 = true
            · obtain ⟨k, hk⟩ := deriv1_affine_const hAff i0
              refine ⟨k, fun u => ?_⟩
              have hu := hk (pad00 u)
              unfold deriv1 at hu
              dsimp only at hu
              rw [hLD_eq, hLD_eq] at hu
              have hdrop1 : drop2 (setCoord (pad00 u) i0 true) = u := by
                funext j; unfold drop2 setCoord pad00
                have hne : (⟨j.val + 2, by omega⟩ : Fin (m2 + 2)) ≠ i0 := by
                  intro e; have := congrArg Fin.val e; dsimp [i0] at this; omega
                have hnot : ¬ (j.val + 2 < 2) := by omega
                simp only [hne, hnot, ↓reduceIte, ↓reduceDIte]
                exact congrArg u (Fin.ext (by dsimp only; omega))
              have hdrop0 : drop2 (setCoord (pad00 u) i0 false) = u := by
                funext j; unfold drop2 setCoord pad00
                have hne : (⟨j.val + 2, by omega⟩ : Fin (m2 + 2)) ≠ i0 := by
                  intro e; have := congrArg Fin.val e; dsimp [i0] at this; omega
                have hnot : ¬ (j.val + 2 < 2) := by omega
                simp only [hne, hnot, ↓reduceIte, ↓reduceDIte]
                exact congrArg u (Fin.ext (by dsimp only; omega))
              have h01 : i0 ≠ i1 := by intro e; have := congrArg Fin.val e; dsimp [i0, i1] at this; omega
              rw [hL_split, hL_split, hdrop1, hdrop0, hL'_const,
                  setCoord_self, setCoord_self,
                  setCoord_ne _ i0 i1 true (Ne.symm h01), setCoord_ne _ i0 i1 false (Ne.symm h01), ha0] at hu
              have hp1 : pad00 u i1 = false := by simp [pad00, i1]
              rw [hp1] at hu
              generalize aL i1 = B at hu
              generalize D'' u = Q at hu ⊢
              cases B <;> cases Q <;> simp at hu <;> exact hu.symm
            · have ha1 : aL i1 = true := by
                cases h0 : aL i0
                · cases h1 : aL i1
                  · exact absurd ⟨h0, h1⟩ ha_zero
                  · rfl
                · exact absurd h0 ha0
              obtain ⟨k, hk⟩ := deriv1_affine_const hAff i1
              refine ⟨k, fun u => ?_⟩
              have hu := hk (pad00 u)
              unfold deriv1 at hu
              dsimp only at hu
              rw [hLD_eq, hLD_eq] at hu
              have hdrop1 : drop2 (setCoord (pad00 u) i1 true) = u := by
                funext j; unfold drop2 setCoord pad00
                have hne : (⟨j.val + 2, by omega⟩ : Fin (m2 + 2)) ≠ i1 := by
                  intro e; have := congrArg Fin.val e; dsimp [i1] at this; omega
                have hnot : ¬ (j.val + 2 < 2) := by omega
                simp only [hne, hnot, ↓reduceIte, ↓reduceDIte]
                exact congrArg u (Fin.ext (by dsimp only; omega))
              have hdrop0 : drop2 (setCoord (pad00 u) i1 false) = u := by
                funext j; unfold drop2 setCoord pad00
                have hne : (⟨j.val + 2, by omega⟩ : Fin (m2 + 2)) ≠ i1 := by
                  intro e; have := congrArg Fin.val e; dsimp [i1] at this; omega
                have hnot : ¬ (j.val + 2 < 2) := by omega
                simp only [hne, hnot, ↓reduceIte, ↓reduceDIte]
                exact congrArg u (Fin.ext (by dsimp only; omega))
              have h01 : i0 ≠ i1 := by intro e; have := congrArg Fin.val e; dsimp [i0, i1] at this; omega
              rw [hL_split, hL_split, hdrop1, hdrop0, hL'_const,
                  setCoord_self, setCoord_self,
                  setCoord_ne _ i1 i0 true h01, setCoord_ne _ i1 i0 false h01, ha1] at hu
              have hp0 : pad00 u i0 = false := by simp [pad00, i0]
              rw [hp0] at hu
              generalize aL i0 = A at hu
              generalize D'' u = Q at hu ⊢
              cases A <;> cases Q <;> simp at hu <;> exact hu.symm
          obtain ⟨kD, hkD⟩ := hD''_const
          have hr''0 : r'' = 0 := by
            by_cases h0 : r'' = 0
            · exact h0
            · exfalso
              have hm2_2 : 2 ≤ m2 := by omega
              let u0 := zeroBit m2
              let u11 := pairBit (n := m2) ⟨0, by omega⟩ ⟨1, by omega⟩
              have hD0 : D'' u0 = c := by
                unfold D'' evalDickson u0 zeroBit
                have hs : xorSum r'' (fun t => if h : 2 * t.val + 1 < m2 then false && false else false) = false := by
                  refine Eq.trans (xorSum_congr ?_) (xorSum_zero r''); intro t; split <;> rfl
                have ht : (if h : hasTail = true ∧ 2 * r'' < m2 then false else false) = false := by
                  split <;> rfl
                rw [hs, ht, bool_xor_false, bool_xor_false]
              have hD11 : D'' u11 = xor c true := by
                unfold D'' evalDickson u11 pairBit
                cases r'' with
                | zero => contradiction
                | succ r3 =>
                  rw [xorSum_succ_front r3]
                  have hfirst : (if h : 2 * (⟨0, Nat.zero_lt_succ r3⟩ : Fin (r3 + 1)).val + 1 < m2 then
                      (xor (decide ((⟨2 * (⟨0, Nat.zero_lt_succ r3⟩ : Fin (r3 + 1)).val, by dsimp only; omega⟩ : Fin m2) = ⟨0, by omega⟩))
                           (decide ((⟨2 * (⟨0, Nat.zero_lt_succ r3⟩ : Fin (r3 + 1)).val, by dsimp only; omega⟩ : Fin m2) = ⟨1, by omega⟩))) &&
                      (xor (decide ((⟨2 * (⟨0, Nat.zero_lt_succ r3⟩ : Fin (r3 + 1)).val + 1, h⟩ : Fin m2) = ⟨0, by omega⟩))
                           (decide ((⟨2 * (⟨0, Nat.zero_lt_succ r3⟩ : Fin (r3 + 1)).val + 1, h⟩ : Fin m2) = ⟨1, by omega⟩)))
                    else false) = true := by
                    have hlt1 : 1 < m2 := by omega
                    have hne01 : (⟨0, by omega⟩ : Fin m2) ≠ ⟨1, by omega⟩ := by
                      intro e; have := congrArg Fin.val e; dsimp only at this; omega
                    simp [hlt1, hne01, Ne.symm hne01]
                  have hrest : xorSum r3 (fun i =>
                      if h : 2 * (i.val + 1) + 1 < m2 then
                        (xor (decide ((⟨2 * (i.val + 1), by omega⟩ : Fin m2) = ⟨0, by omega⟩))
                             (decide ((⟨2 * (i.val + 1), by omega⟩ : Fin m2) = ⟨1, by omega⟩))) &&
                        (xor (decide ((⟨2 * (i.val + 1) + 1, h⟩ : Fin m2) = ⟨0, by omega⟩))
                             (decide ((⟨2 * (i.val + 1) + 1, h⟩ : Fin m2) = ⟨1, by omega⟩)))
                      else false) = false := by
                    refine Eq.trans (xorSum_congr ?_) (xorSum_zero r3)
                    intro i
                    by_cases hi : 2 * (i.val + 1) + 1 < m2
                    · simp only [hi, ↓reduceDIte]
                      have hne0 : (⟨2 * (i.val + 1), by omega⟩ : Fin m2) ≠ ⟨0, by omega⟩ := by
                        intro e; have := congrArg Fin.val e; dsimp only at this; omega
                      have hne1 : (⟨2 * (i.val + 1), by omega⟩ : Fin m2) ≠ ⟨1, by omega⟩ := by
                        intro e; have := congrArg Fin.val e; dsimp only at this; omega
                      simp [hne0, hne1]
                    · simp [hi]
                  have htail0 : (if h : hasTail = true ∧ 2 * (r3 + 1) < m2 then
                      xor (decide ((⟨2 * (r3 + 1), h.2⟩ : Fin m2) = ⟨0, by omega⟩))
                          (decide ((⟨2 * (r3 + 1), h.2⟩ : Fin m2) = ⟨1, by omega⟩))
                    else false) = false := by
                    by_cases ht : hasTail = true ∧ 2 * (r3 + 1) < m2
                    · simp only [ht]
                      have hne0 : (⟨2 * (r3 + 1), ht.2⟩ : Fin m2) ≠ ⟨0, by omega⟩ := by
                        intro e; have := congrArg Fin.val e; dsimp only at this; omega
                      have hne1 : (⟨2 * (r3 + 1), ht.2⟩ : Fin m2) ≠ ⟨1, by omega⟩ := by
                        intro e; have := congrArg Fin.val e; dsimp only at this; omega
                      simp [hne0, hne1]
                    · simp [ht]
                  rw [hfirst, hrest, htail0, bool_xor_false, bool_xor_false]
              have hcontra : c = xor c true :=
                hD0.symm.trans ((hkD u0).trans ((hkD u11).symm.trans hD11))
              cases c <;> cases hcontra
          subst hr''0
          have htailF : hasTail = false := by
            cases hht : hasTail
            · rfl
            · exfalso
              have hm2_pos : 0 < m2 := by have := htail hht; omega
              have hD0 : D'' (zeroBit m2) = c := by
                unfold D'' evalDickson zeroBit
                simp [xorSum, hht, hm2_pos]
              have hD1 : D'' (unitBit ⟨0, hm2_pos⟩) = xor c true := by
                unfold D'' evalDickson unitBit
                cases c <;> simp [xorSum, hht, hm2_pos]
              have hcontra : c = xor c true :=
                hD0.symm.trans ((hkD (zeroBit m2)).trans ((hkD (unitBit ⟨0, hm2_pos⟩)).symm.trans hD1))
              cases c <;> cases hcontra
          subst htailF
          have hD''_eq : ∀ u : BitString m2, D'' u = c := fun u => by
            unfold D'' evalDickson
            simp [xorSum]
          constructor
          · intro hc w
            rw [hLD_eq w, hD''_eq, hc.2.2, bool_and_true]
          · intro hnot w
            have hcf : c = false := by
              cases hc : c
              · rfl
              · exact absurd ⟨rfl, rfl, hc⟩ hnot
            rw [hLD_eq w, hD''_eq, hcf, bool_and_false]

/-- Universal All-`n` Quadratic Product Rigidity:
    Whenever `P1`, `P2`, and `P1 && P2` are all quadratic on `n` bits, there exist
    `c1 c2 : Bool` and `R : BitString n → Bool` with `IsRankLe2Quad R` such that
    `∀ x, (P1 x && P2 x) = xor (xor (c1 && P1 x) (c2 && P2 x)) (R x)`. -/
theorem universal_quad_product_rigidity {n : Nat} (P1 P2 : BitString n → Bool)
    (h1 : IsQuad P1) (h2 : IsQuad P2) (h12 : IsQuad (fun x => P1 x && P2 x)) :
    ∃ (c1 c2 : Bool) (R : BitString n → Bool),
      IsRankLe2Quad R ∧
      ∀ x : BitString n, (P1 x && P2 x) = xor (xor (c1 && P1 x) (c2 && P2 x)) (R x) := by
  obtain ⟨Q1, hQ1⟩ := h1
  obtain ⟨T, r, hasTail, c, hr, htail, hDick⟩ := dickson_normal_form_universal n Q1
  let D : BitString n → Bool := evalDickson n r hasTail c
  let G : BitString n → Bool := fun x => P2 (T.toFun x)
  have hD_eq : ∀ x, P1 (T.toFun x) = D x := fun x => by rw [hQ1, hDick x]
  have hG_quad : IsQuad G := isQuad_comp_affineEquiv T h2
  have hDG_quad : IsQuad (fun x => D x && G x) := by
    have hcomp := isQuad_comp_affineEquiv T h12
    obtain ⟨Qp, hQp⟩ := hcomp
    refine ⟨Qp, fun x => ?_⟩
    dsimp only
    rw [← hD_eq x]
    exact hQp x
  suffices hDG : ∃ (c1 c2 : Bool) (R' : BitString n → Bool),
      IsRankLe2Quad R' ∧
      ∀ x : BitString n, (D x && G x) = xor (xor (c1 && D x) (c2 && G x)) (R' x) by
    obtain ⟨c1, c2, R', hR', hEq⟩ := hDG
    refine ⟨c1, c2, fun y => R' (T.symm.toFun y), isRankLe2Quad_comp_affineEquiv T.symm hR', fun y => ?_⟩
    dsimp only
    have h := hEq (T.invFun y)
    rw [← hD_eq (T.invFun y)] at h
    dsimp only [G] at h
    rw [T.right_inv y, ← T.symm_toFun y] at h
    exact h
  cases r with
  | zero =>
    cases hasTail
    · have hDc : ∀ x, D x = c := fun x => by simp [D, evalDickson, xorSum]
      refine ⟨false, c, fun _ => false, isRankLe2Quad_const false, fun x => ?_⟩
      rw [hDc x]
      simp
    · have hn1 : 0 < n := by have := htail rfl; omega
      let i0 : Fin n := ⟨0, hn1⟩
      have hDx : ∀ x, D x = xor c (x i0) := fun x => by
        simp [D, evalDickson, xorSum, hn1, i0]
      let S : F2AffineEquiv n := F2AffineEquiv.ofShift (fun t => if t = i0 then c else false)
      let G' : BitString n → Bool := fun x => G (S.toFun x)
      have hG'_quad : IsQuad G' := isQuad_comp_affineEquiv S hG_quad
      obtain ⟨QG', hQG'⟩ := hG'_quad
      have hProd' : IsQuad (fun x => x i0 && G' x) := by
        have hcomp := isQuad_comp_affineEquiv S hDG_quad
        obtain ⟨Qp, hQp⟩ := hcomp
        refine ⟨Qp, fun x => ?_⟩
        dsimp only
        have hDS : D (S.toFun x) = x i0 := by
          rw [hDx]
          unfold F2AffineEquiv.toFun S F2AffineEquiv.ofShift F2LinearEquiv.id xorVec
          dsimp only
          simp only [↓reduceIte]
          rw [bool_xor_comm (x i0) c, bool_xor_cancel_left]
        rw [← hDS]
        exact hQp x
      have hq_pos : ∀ a b : Fin n, 0 < a.val → a.val < b.val → QG'.quad a b = false := by
        intro a b ha hab
        have htd := quad_third_deriv_zero hProd' b a i0 (zeroBit n)
        have hstep1 : ∀ z, deriv1 (fun x => x i0 && G' x) i0 z = G' (setCoord z i0 true) := by
          intro z; unfold deriv1; dsimp only; rw [setCoord_self, setCoord_self]; simp
        have ha0 : a ≠ i0 := fun e => by have := congrArg Fin.val e; dsimp [i0] at this; omega
        have hb0 : b ≠ i0 := fun e => by have := congrArg Fin.val e; dsimp [i0] at this; omega
        have hstep2 : ∀ z, deriv1 (deriv1 (fun x => x i0 && G' x) i0) a z =
            deriv1 G' a (setCoord z i0 true) := by
          intro z
          rw [deriv1_congr hstep1 a z]
          unfold deriv1
          dsimp only
          have h1 : setCoord (setCoord z a true) i0 true = setCoord (setCoord z i0 true) a true := by
            funext t; unfold setCoord
            by_cases ht0 : t = i0
            · subst ht0; simp [Ne.symm ha0]
            · by_cases hta : t = a <;> simp [ht0, hta]
          have h2 : setCoord (setCoord z a false) i0 true = setCoord (setCoord z i0 true) a false := by
            funext t; unfold setCoord
            by_cases ht0 : t = i0
            · subst ht0; simp [Ne.symm ha0]
            · by_cases hta : t = a
              · subst hta; simp [ht0]
              · simp [ht0, hta]
          rw [h1, h2]
        have hstep3 : deriv1 (deriv1 (deriv1 (fun x => x i0 && G' x) i0) a) b (zeroBit n) =
            deriv1 (deriv1 G' a) b (setCoord (zeroBit n) i0 true) := by
          rw [deriv1_congr hstep2 b (zeroBit n)]
          change xor (deriv1 G' a (setCoord (setCoord (zeroBit n) b true) i0 true))
                     (deriv1 G' a (setCoord (setCoord (zeroBit n) b false) i0 true)) =
                 xor (deriv1 G' a (setCoord (setCoord (zeroBit n) i0 true) b true))
                     (deriv1 G' a (setCoord (setCoord (zeroBit n) i0 true) b false))
          have h1 : setCoord (setCoord (zeroBit n) b true) i0 true =
              setCoord (setCoord (zeroBit n) i0 true) b true := by
            funext t; unfold setCoord
            by_cases ht0 : t = i0
            · subst ht0; simp [Ne.symm hb0]
            · by_cases htb : t = b <;> simp [ht0, htb]
          have h2 : setCoord (setCoord (zeroBit n) b false) i0 true =
              setCoord (setCoord (zeroBit n) i0 true) b false := by
            funext t; unfold setCoord
            by_cases ht0 : t = i0
            · subst ht0; simp [Ne.symm hb0]
            · by_cases htb : t = b
              · subst htb; simp [ht0]
              · simp [ht0, htb]
          rw [h1, h2]
        rw [hstep3] at htd
        have hsd : deriv1 (deriv1 G' a) b (setCoord (zeroBit n) i0 true) = altMat QG' a b := by
          have h1 : ∀ z, deriv1 G' a z = deriv1 (evalQuad QG') a z := fun z => deriv1_congr hQG' a z
          rw [deriv1_congr h1 b _, evalQuad_secondDeriv]
        rw [hsd] at htd
        unfold altMat at htd
        simp [hab] at htd
        exact htd
      have hRank' : IsRankLe2Quad (fun x => x i0 && G' x) := by
        let L : BitString n → Bool := fun x =>
          xor QG'.const
              (xorSum n (fun j => xor (QG'.lin j) (if i0.val < j.val then QG'.quad i0 j else false) && x j))
        have hEqL : ∀ x : BitString n, (x i0 && G' x) = (x i0 && L x) := by
          intro x
          cases hx0 : x i0
          · simp
          · simp only [Bool.true_and]
            rw [hQG' x]
            unfold evalQuad
            dsimp only [L]
            have hq_only0 : xorSum n (fun i => xorSum n (fun j =>
                if i.val < j.val then QG'.quad i j && (x i && x j) else false)) =
                xorSum n (fun j => (if i0.val < j.val then QG'.quad i0 j else false) && x j) := by
              have houter : xorSum n (fun i => xorSum n (fun j =>
                  if i.val < j.val then QG'.quad i j && (x i && x j) else false)) =
                  xorSum n (fun i => if i = i0 then
                    xorSum n (fun j => (if i0.val < j.val then QG'.quad i0 j else false) && x j)
                  else false) := by
                apply xorSum_congr; intro i
                by_cases hi : i = i0
                · subst hi
                  simp only [↓reduceIte]
                  apply xorSum_congr; intro j
                  by_cases hlt : i0.val < j.val
                  · simp [hlt, hx0]
                  · simp [hlt]
                · simp only [hi, ↓reduceIte]
                  refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
                  intro j
                  by_cases hlt : i.val < j.val
                  · have hipos : 0 < i.val := by
                      have hne : i.val ≠ 0 := fun e => hi (Fin.ext e)
                      omega
                    simp [hlt, hq_pos i j hipos hlt]
                  · simp [hlt]
              rw [houter]
              exact xorSum_single_true i0 _
            rw [hq_only0, ← xorSum_xor]
            congr 1
            apply xorSum_congr; intro j
            exact (bool_and_xor_right _ _ _).symm
        have hmul : IsRankLe2Quad (fun x => x i0 && L x) :=
          isRankLe2Quad_of_affine_mul (isAffine_coord i0) ⟨QG'.const, _, fun _ => rfl⟩
        obtain ⟨a, b, c0, l, hrep⟩ := hmul
        refine ⟨a, b, c0, l, fun x => ?_⟩
        dsimp only
        exact (hEqL x).trans (hrep x)
      have hRank : IsRankLe2Quad (fun x => D x && G x) := by
        have hcomp := isRankLe2Quad_comp_affineEquiv S.symm hRank'
        obtain ⟨a, b, c0, l, hrep⟩ := hcomp
        refine ⟨a, b, c0, l, fun x => ?_⟩
        dsimp only
        rw [← hrep x]
        dsimp only
        rw [S.symm_toFun]
        dsimp only [G']
        rw [S.right_inv x]
        congr 1
        rw [hDx x]
        unfold F2AffineEquiv.invFun S F2AffineEquiv.ofShift F2LinearEquiv.id xorVec
        dsimp only
        simp [bool_xor_comm]
      refine ⟨false, false, fun x => D x && G x, hRank, fun x => ?_⟩
      simp
  | succ r' =>
    cases r' with
    | zero =>
      have hn2 : 2 ≤ n := by omega
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      cases hasTail
      · have hDx : ∀ x, D x = xor c (x i0 && x i1) := fun x => by
          unfold D evalDickson
          have hlt : 2 * (0 : Nat) + 1 < n := by omega
          simp [xorSum, hlt, i0, i1]
        have hProd01 : IsQuad (fun x => (x i0 && x i1) && G x) := by
          have heq : (fun x => (x i0 && x i1) && G x) =
              (fun x => xor (D x && G x) (c && G x)) := by
            funext x; rw [hDx x, bool_and_xor_right, bool_xor_comm (c && G x), bool_xor_cancel_right]
          rw [heq]
          exact isQuad_xor hDG_quad (isQuad_and_const c hG_quad)
        obtain ⟨k, hk⟩ := and_x0x1_isQuad_const hn2 G hG_quad hProd01
        refine ⟨false, c, fun x => k && (x i0 && x i1),
                isRankLe2Quad_and_const k (isRankLe2Quad_of_affine_mul (isAffine_coord i0) (isAffine_coord i1)),
                fun x => ?_⟩
        dsimp only
        rw [hDx x, bool_and_xor_right, hk x]
        simp [i0, i1]
      · have hn3 : 3 ≤ n := by have := htail rfl; omega
        let i2 : Fin n := ⟨2, by omega⟩
        have hDx : ∀ x, D x = xor c (xor (x i0 && x i1) (x i2)) := fun x => by
          unfold D evalDickson
          have hlt1 : 2 * (0 : Nat) + 1 < n := by omega
          have hlt2 : 2 * 1 < n := by omega
          simp [xorSum, hlt1, hlt2, i0, i1, i2]
        let S : F2AffineEquiv n := F2AffineEquiv.ofShift (fun t => if t = i2 then c else false)
        let D' : BitString n → Bool := fun x => xor (x i0 && x i1) (x i2)
        let G' : BitString n → Bool := fun x => G (S.toFun x)
        have hDS : ∀ x, D (S.toFun x) = D' x := by
          intro x; rw [hDx]
          unfold F2AffineEquiv.toFun S F2AffineEquiv.ofShift F2LinearEquiv.id xorVec
          dsimp only [D']
          have h02 : i0 ≠ i2 := fun e => by have := congrArg Fin.val e; dsimp [i0, i2] at this; omega
          have h12 : i1 ≠ i2 := fun e => by have := congrArg Fin.val e; dsimp [i1, i2] at this; omega
          simp only [h02, h12, ↓reduceIte, bool_xor_false]
          generalize (x i0 && x i1) = P; generalize x i2 = x2
          cases c <;> cases P <;> cases x2 <;> rfl
        have hG'_quad : IsQuad G' := isQuad_comp_affineEquiv S hG_quad
        have hP'_quad : IsQuad (fun x => D' x && G' x) := by
          have hcomp := isQuad_comp_affineEquiv S hDG_quad
          obtain ⟨Qp, hQp⟩ := hcomp
          refine ⟨Qp, fun x => ?_⟩
          dsimp only
          rw [← hDS x]
          exact hQp x
        let U : BitString n → Bool := deriv1 (fun x => D' x && G' x) i2
        have hU_aff : IsAffine U := isQuad_partialDeriv hP'_quad i2
        let B : BitString n → Bool := fun x => G' (setCoord x i2 false)
        have hB_quad : IsQuad B := isQuad_setCoord hG'_quad i2 false
        have hP0_quad : IsQuad (fun x => (x i0 && x i1) && B x) := by
          have hset := isQuad_setCoord hP'_quad i2 false
          obtain ⟨Qp0, hQp0⟩ := hset
          refine ⟨Qp0, fun x => ?_⟩
          dsimp only
          have h02 : i0 ≠ i2 := fun e => by have := congrArg Fin.val e; dsimp [i0, i2] at this; omega
          have h12 : i1 ≠ i2 := fun e => by have := congrArg Fin.val e; dsimp [i1, i2] at this; omega
          have hD'0 : D' (setCoord x i2 false) = (x i0 && x i1) := by
            dsimp only [D']
            rw [setCoord_ne x i2 i0 false h02, setCoord_ne x i2 i1 false h12, setCoord_self, bool_xor_false]
          rw [← hD'0]
          exact hQp0 x
        obtain ⟨k, hk⟩ := and_x0x1_isQuad_const hn2 B hB_quad hP0_quad
        have hP'_eq : ∀ x : BitString n,
            (D' x && G' x) = xor (k && D' x) (x i2 && xor (U x) k) := by
          intro x
          have h02 : i0 ≠ i2 := fun e => by have := congrArg Fin.val e; dsimp [i0, i2] at this; omega
          have h12 : i1 ≠ i2 := fun e => by have := congrArg Fin.val e; dsimp [i1, i2] at this; omega
          have hD'0 : D' (setCoord x i2 false) = (x i0 && x i1) := by
            dsimp only [D']
            rw [setCoord_ne x i2 i0 false h02, setCoord_ne x i2 i1 false h12, setCoord_self, bool_xor_false]
          have hslice0 : (D' (setCoord x i2 false) && G' (setCoord x i2 false)) = (k && (x i0 && x i1)) := by
            rw [hD'0]; exact hk x
          have hlin2 : (D' x && G' x) =
              xor (x i2 && U x) (D' (setCoord x i2 false) && G' (setCoord x i2 false)) := by
            dsimp only [U]; unfold deriv1; dsimp only
            cases hx2 : x i2
            · have hs : setCoord x i2 false = x := by rw [← hx2, setCoord_same]
              rw [hs]; simp
            · have hs : setCoord x i2 true = x := by rw [← hx2, setCoord_same]
              rw [hs]; simp
          rw [hlin2, hslice0]
          dsimp only [D']
          generalize (x i0 && x i1) = P; generalize x i2 = x2; generalize U x = u
          cases k <;> cases P <;> cases x2 <;> cases u <;> rfl
        have hR'_r2 : IsRankLe2Quad (fun x => x i2 && xor (U x) k) :=
          isRankLe2Quad_of_affine_mul (isAffine_coord i2) (isAffine_xor hU_aff (isAffine_const k))
        refine ⟨k, false, fun x => (S.symm.toFun x i2) && xor (U (S.symm.toFun x)) k,
                isRankLe2Quad_comp_affineEquiv S.symm hR'_r2, fun x => ?_⟩
        dsimp only
        have h := hP'_eq (S.invFun x)
        rw [← hDS (S.invFun x)] at h
        dsimp only [G'] at h
        rw [S.right_inv x, ← S.symm_toFun x] at h
        rw [h]
        simp
    | succ r'' =>
      have hn4 : 4 ≤ n := by omega
      cases n with
      | zero => omega
      | succ n1 =>
        cases n1 with
        | zero => omega
        | succ m =>
          let i0 : Fin (m + 2) := ⟨0, by omega⟩
          let i1 : Fin (m + 2) := ⟨1, by omega⟩
          let D' : BitString m → Bool := evalDickson m (r'' + 1) hasTail c
          have hD_split : ∀ x : BitString (m + 2), D x = xor (x i0 && x i1) (D' (drop2 x)) :=
            fun x => evalDickson_succ_r m (r'' + 1) hasTail c x
          obtain ⟨QG, hQG⟩ := hG_quad
          let γ : Bool := QG.quad i0 i1
          let L0 : BitString m → Bool := fun w =>
            xor (QG.lin i0) (xorSum m (fun k => QG.quad i0 ⟨k.val + 2, by omega⟩ && w k))
          let L1 : BitString m → Bool := fun w =>
            xor (QG.lin i1) (xorSum m (fun k => QG.quad i1 ⟨k.val + 2, by omega⟩ && w k))
          let G' : BitString m → Bool := fun w => evalQuad QG (pad00 w)
          have hG_split : ∀ x : BitString (m + 2),
              G x = xor (γ && (x i0 && x i1))
                        (xor (x i0 && L0 (drop2 x))
                             (xor (x i1 && L1 (drop2 x))
                                  (G' (drop2 x)))) := fun x => by
            rw [hQG x]
            exact evalQuad_split2 QG x
          obtain ⟨QP, hQP⟩ := hDG_quad
          let const01 : Bool := QP.quad i0 i1
          let δ : Bool := xor γ const01
          have hDG_at : ∀ (w : BitString m) (b0 b1 : Bool),
              let x := setCoord (setCoord (pad00 w) i0 b0) i1 b1
              (D x && G x) =
                (xor (b0 && b1) (D' w) &&
                 xor (γ && (b0 && b1)) (xor (b0 && L0 w) (xor (b1 && L1 w) (G' w)))) := by
            intro w b0 b1 x
            have hdrop : drop2 x = w := by
              funext k; dsimp only [x]; unfold drop2 setCoord pad00
              have hk0 : (⟨k.val + 2, by omega⟩ : Fin (m + 2)) ≠ i0 := by
                intro e; have := congrArg Fin.val e; dsimp [i0] at this; omega
              have hk1 : (⟨k.val + 2, by omega⟩ : Fin (m + 2)) ≠ i1 := by
                intro e; have := congrArg Fin.val e; dsimp [i1] at this; omega
              have hnot : ¬ (k.val + 2 < 2) := by omega
              simp only [hk0, hk1, hnot, ↓reduceIte, ↓reduceDIte]
              exact congrArg w (Fin.ext (by dsimp only; omega))
            have h01 : i0 ≠ i1 := by intro e; have := congrArg Fin.val e; dsimp [i0, i1] at this; omega
            have hx0 : x i0 = b0 := by dsimp only [x]; rw [setCoord_ne _ i1 i0 b1 h01, setCoord_self]
            have hx1 : x i1 = b1 := by dsimp only [x]; rw [setCoord_self]
            rw [hD_split x, hG_split x, hdrop, hx0, hx1]
          have hG'_eq : ∀ w : BitString m,
              G' w = xor (γ && D' w) (xor (L0 w) (xor (L1 w) δ)) := by
            intro w
            have hsd : deriv1 (deriv1 (fun x => D x && G x) i1) i0 (pad00 w) = const01 := by
              have h1 : ∀ z, deriv1 (fun x => D x && G x) i1 z = deriv1 (evalQuad QP) i1 z :=
                fun z => deriv1_congr hQP i1 z
              rw [deriv1_congr h1 i0 (pad00 w), evalQuad_secondDeriv]
              unfold altMat; dsimp [i0, i1, const01]
            unfold deriv1 at hsd
            dsimp only at hsd
            have h11 := hDG_at w true true
            have h10 := hDG_at w true false
            have h01' := hDG_at w false true
            have h00 := hDG_at w false false
            dsimp only at h11 h10 h01' h00
            rw [h11, h10, h01', h00] at hsd
            dsimp only [δ]
            generalize γ = gv at hsd ⊢
            generalize const01 = c01 at hsd ⊢
            generalize D' w = d at hsd ⊢
            generalize L0 w = l0 at hsd ⊢
            generalize L1 w = l1 at hsd ⊢
            generalize G' w = g at hsd ⊢
            cases gv <;> cases c01 <;> cases d <;> cases l0 <;> cases l1 <;> cases g <;>
              simp at hsd ⊢
          have hL0D_aff : IsAffine (fun w : BitString m => L0 w && D' w) := by
            have hderiv_aff : IsAffine (fun w : BitString m =>
                deriv1 (fun x => D x && G x) i0 (pad00 w)) := by
              let Tpad : AffineMap m (m + 2) := {
                c := fun _ => false
                M := fun t k => if h : t.val < 2 then false else decide (t.val - 2 = k.val)
              }
              have hTpad : ∀ w, evalAffine Tpad w = pad00 w := by
                intro w; funext t; unfold evalAffine pad00; dsimp only [Tpad]
                rw [bool_false_xor]
                by_cases ht : t.val < 2
                · simp [ht, xorSum_zero]
                · simp only [ht, ↓reduceDIte]
                  let k0 : Fin m := ⟨t.val - 2, by omega⟩
                  have hc : xorSum m (fun k => decide (t.val - 2 = k.val) && w k) =
                      xorSum m (fun k => decide (k = k0) && w k) := by
                    apply xorSum_congr; intro k
                    by_cases hk : k = k0
                    · subst hk; simp [k0]
                    · have hne : t.val - 2 ≠ k.val := fun e => hk (Fin.ext e.symm)
                      simp [hk, hne]
                  rw [hc, xorSum_decide_eq k0 w]
              obtain ⟨c0, a0, hca⟩ := isAffine_comp_affineMap Tpad (isQuad_partialDeriv ⟨QP, hQP⟩ i0)
              refine ⟨c0, a0, fun w => ?_⟩
              dsimp only
              rw [← hTpad w]
              exact hca w
            obtain ⟨c0, a0, hca⟩ := hderiv_aff
            refine ⟨c0, a0, fun w => ?_⟩
            dsimp only
            rw [← hca w]
            unfold deriv1
            dsimp only
            have h1 : setCoord (pad00 w) i0 true = setCoord (setCoord (pad00 w) i0 true) i1 false := by
              funext t; unfold setCoord pad00
              by_cases ht1 : t = i1
              · subst ht1; simp [i0, i1]
              · simp [ht1]
            have h0 : setCoord (pad00 w) i0 false = setCoord (setCoord (pad00 w) i0 false) i1 false := by
              funext t; unfold setCoord pad00
              by_cases ht1 : t = i1
              · subst ht1; simp [i0, i1]
              · simp [ht1]
            rw [h1, h0, hDG_at w true false, hDG_at w false false]
            generalize γ = gv; generalize D' w = d; generalize L0 w = l0
            generalize L1 w = l1; generalize G' w = g
            cases gv <;> cases d <;> cases l0 <;> cases l1 <;> cases g <;> rfl
          have hL1D_aff : IsAffine (fun w : BitString m => L1 w && D' w) := by
            have hderiv_aff : IsAffine (fun w : BitString m =>
                deriv1 (fun x => D x && G x) i1 (pad00 w)) := by
              let Tpad : AffineMap m (m + 2) := {
                c := fun _ => false
                M := fun t k => if h : t.val < 2 then false else decide (t.val - 2 = k.val)
              }
              have hTpad : ∀ w, evalAffine Tpad w = pad00 w := by
                intro w; funext t; unfold evalAffine pad00; dsimp only [Tpad]
                rw [bool_false_xor]
                by_cases ht : t.val < 2
                · simp [ht, xorSum_zero]
                · simp only [ht, ↓reduceDIte]
                  let k0 : Fin m := ⟨t.val - 2, by omega⟩
                  have hc : xorSum m (fun k => decide (t.val - 2 = k.val) && w k) =
                      xorSum m (fun k => decide (k = k0) && w k) := by
                    apply xorSum_congr; intro k
                    by_cases hk : k = k0
                    · subst hk; simp [k0]
                    · have hne : t.val - 2 ≠ k.val := fun e => hk (Fin.ext e.symm)
                      simp [hk, hne]
                  rw [hc, xorSum_decide_eq k0 w]
              obtain ⟨c0, a0, hca⟩ := isAffine_comp_affineMap Tpad (isQuad_partialDeriv ⟨QP, hQP⟩ i1)
              refine ⟨c0, a0, fun w => ?_⟩
              dsimp only
              rw [← hTpad w]
              exact hca w
            obtain ⟨c0, a0, hca⟩ := hderiv_aff
            refine ⟨c0, a0, fun w => ?_⟩
            dsimp only
            rw [← hca w]
            unfold deriv1
            dsimp only
            have h1 : setCoord (pad00 w) i1 true = setCoord (setCoord (pad00 w) i0 false) i1 true := by
              funext t; unfold setCoord pad00
              by_cases ht1 : t = i1
              · subst ht1; simp
              · by_cases ht0 : t = i0
                · subst ht0; simp [i0]
                · simp [ht0, ht1]
            have h0 : setCoord (pad00 w) i1 false = setCoord (setCoord (pad00 w) i0 false) i1 false := by
              funext t; unfold setCoord pad00
              by_cases ht1 : t = i1
              · subst ht1; simp
              · by_cases ht0 : t = i0
                · subst ht0; simp [i0]
                · simp [ht0, ht1]
            rw [h1, h0, hDG_at w false true, hDG_at w false false]
            generalize γ = gv; generalize D' w = d; generalize L0 w = l0
            generalize L1 w = l1; generalize G' w = g
            cases gv <;> cases d <;> cases l0 <;> cases l1 <;> cases g <;> rfl
          have hL0_aff : IsAffine L0 := ⟨QG.lin i0, fun k => QG.quad i0 ⟨k.val + 2, by omega⟩, fun _ => rfl⟩
          have hL1_aff : IsAffine L1 := ⟨QG.lin i1, fun k => QG.quad i1 ⟨k.val + 2, by omega⟩, fun _ => rfl⟩
          have hclass0 := affine_mul_dickson_is_affine (m := m) (r' := r'' + 1) (by omega) (by omega)
            hasTail c (fun ht => by have := htail ht; omega) L0 hL0_aff hL0D_aff
          have hclass1 := affine_mul_dickson_is_affine (m := m) (r' := r'' + 1) (by omega) (by omega)
            hasTail c (fun ht => by have := htail ht; omega) L1 hL1_aff hL1D_aff
          by_cases hspec : r'' + 1 = 1 ∧ hasTail = false ∧ c = true
          · have h0eq := hclass0.1 hspec
            have h1eq := hclass1.1 hspec
            refine ⟨δ, true, fun _ => δ, isRankLe2Quad_const δ, fun x => ?_⟩
            rw [hD_split x, hG_split x, hG'_eq (drop2 x)]
            have h0x : (L0 (drop2 x) && D' (drop2 x)) = L0 (drop2 x) := h0eq (drop2 x)
            have h1x : (L1 (drop2 x) && D' (drop2 x)) = L1 (drop2 x) := h1eq (drop2 x)
            dsimp only [δ]
            generalize γ = gv; generalize const01 = c01
            generalize x i0 = x0; generalize x i1 = x1
            generalize D' (drop2 x) = d at h0x h1x ⊢
            generalize L0 (drop2 x) = l0 at h0x ⊢
            generalize L1 (drop2 x) = l1 at h1x ⊢
            cases gv <;> cases c01 <;> cases x0 <;> cases x1 <;>
              cases d <;> cases l0 <;> cases l1 <;> simp at h0x h1x ⊢
          · have h0eq := hclass0.2 hspec
            have h1eq := hclass1.2 hspec
            refine ⟨const01, false, fun _ => false, isRankLe2Quad_const false, fun x => ?_⟩
            rw [hD_split x, hG_split x, hG'_eq (drop2 x)]
            have h0x : (L0 (drop2 x) && D' (drop2 x)) = false := h0eq (drop2 x)
            have h1x : (L1 (drop2 x) && D' (drop2 x)) = false := h1eq (drop2 x)
            dsimp only [δ]
            generalize γ = gv; generalize const01 = c01
            generalize x i0 = x0; generalize x i1 = x1
            generalize D' (drop2 x) = d at h0x h1x ⊢
            generalize L0 (drop2 x) = l0 at h0x ⊢
            generalize L1 (drop2 x) = l1 at h1x ⊢
            cases gv <;> cases c01 <;> cases x0 <;> cases x1 <;>
              cases d <;> cases l0 <;> cases l1 <;> simp at h0x h1x ⊢

/-! ## Section 5: Square `F_2` Invertibility and Universal `m`-Gate Quadratic Rigidity -/

/-- Any injective endomorphism `f : Fin N → Fin N` is surjective (via `pigeonhole_compression_collision`). -/
theorem fin_injective_surjective {N : Nat} (f : Fin N → Fin N)
    (hinj : ∀ x y : Fin N, f x = f y → x = y) :
    ∀ b : Fin N, ∃ x : Fin N, f x = b := by
  intro b
  cases hfind : findFin N (fun x => decide (f x = b)) with
  | some x =>
    exact ⟨x, of_decide_eq_true (findFin_some hfind)⟩
  | none =>
    exfalso
    have hnone : ∀ x : Fin N, f x ≠ b := by
      intro x heq
      have hf := findFin_none hfind x
      have ht : decide (f x = b) = true := decide_eq_true heq
      rw [ht] at hf
      cases hf
    cases N with
    | zero => exact Fin.elim0 b
    | succ K =>
      let g : Fin (K + 1) → Fin K := fun x => punchHole b (f x) (hnone x)
      obtain ⟨x, y, hne, hcoll⟩ := pigeonhole_compression_collision (Nat.lt_succ_self K) g
      exact hne (hinj x y (punchHole_injective (hnone x) (hnone y) hcoll))

/-- If a square `F_2` matrix `A : F2Matrix m m` has trivial kernel, then `mulVec A` is bijective. -/
theorem f2_square_surjective_of_ker_trivial {m : Nat} (A : F2Matrix m m)
    (hker : ∀ u : BitString m, (∀ j : Fin m, mulVec A u j = false) → ∀ r : Fin m, u r = false) :
    ∀ b : BitString m, ∃ x : BitString m, mulVec A x = b := by
  have hinj : ∀ x y : BitString m, mulVec A x = mulVec A y → x = y := by
    intro x y hxy
    have hdiff : ∀ j : Fin m, mulVec A (xorVec x y) j = false := by
      intro j
      unfold mulVec xorVec
      rw [dotProd_xor_right]
      have hj := congrFun hxy j
      unfold mulVec at hj
      rw [hj, bool_xor_self]
    have h0 := hker (xorVec x y) hdiff
    funext r
    have hr := h0 r
    dsimp only [xorVec] at hr
    cases hx : x r <;> cases hy : y r <;> simp [hx, hy] at hr ⊢
  let f : Fin (2 ^ m) → Fin (2 ^ m) := fun k => encodeBits (mulVec A (decodeBits k))
  have hfinj : ∀ k1 k2, f k1 = f k2 → k1 = k2 := by
    intro k1 k2 h
    have hm := encodeBits_injective h
    have hd := hinj _ _ hm
    rw [← encodeBits_decodeBits k1, ← encodeBits_decodeBits k2, hd]
  intro b
  obtain ⟨k, hk⟩ := fin_injective_surjective f hfinj (encodeBits b)
  refine ⟨decodeBits k, ?_⟩
  exact encodeBits_injective hk

/-- Linear independence of `F : Fin m → BitString n → Bool` modulo affine functions. -/
def LinIndepModAffine {n m : Nat} (F : Fin m → BitString n → Bool) : Prop :=
  ∀ w : Fin m → Bool,
    IsAffine (fun x => xorSum m (fun r => w r && F r x)) →
    ∀ r : Fin m, w r = false

/-- In any `m`-gate circuit computing `m` quadratics linearly independent modulo affine functions,
    every AND gate lies in `span(F) mod affine` (via a full-rank spanning matrix `V : F2Matrix m m`)
    and is therefore quadratic (`IsQuad`). -/
theorem full_dim_gates_in_span_and_quad {n m : Nat} {F : Fin m → BitString n → Bool}
    (hQuad : ∀ r : Fin m, IsQuad (F r)) (hIndep : LinIndepModAffine F)
    (C : BoolCircuit n m m) (hC : Computes C F) :
    (∃ V : F2Matrix m m,
      (∀ u : Fin m → Bool, (∀ t : Fin m, xorSum m (fun r => u r && V t r) = false) → ∀ r, u r = false) ∧
      (∀ j : Fin m, ∃ A : BitString n → Bool, IsAffine A ∧
        ∀ x : BitString n, evalGates C x j = xor (xorSum m (fun r => V j r && F r x)) (A x))) ∧
    (∀ j : Fin m, IsQuad (fun x => evalGates C x j)) := by
  let M : F2Matrix m m := fun r j => (C.outputs r).oGate j
  let MT : F2Matrix m m := fun j r => M r j
  have hcomb : ∀ (w : Fin m → Bool) (x : BitString n),
      xorSum m (fun r => w r && F r x) =
      xor (xor (xorSum m (fun r => w r && (C.outputs r).oConst))
               (xorSum n (fun i => xorSum m (fun r => w r && (C.outputs r).oIn i) && x i)))
          (xorSum m (fun j => mulVec MT w j && evalGates C x j)) := by
    intro w x
    have hF : xorSum m (fun r => w r && F r x) =
        xorSum m (fun r => w r && evalCircuit C x r) := by
      apply xorSum_congr; intro r; rw [hC x r]
    rw [hF]
    unfold evalCircuit
    dsimp only
    have hsplit : xorSum m (fun r => w r &&
        xor (C.outputs r).oConst
            (xor (xorSum n (fun i => (C.outputs r).oIn i && x i))
                 (xorSum m (fun j => (C.outputs r).oGate j && evalGates C x j)))) =
        xor (xor (xorSum m (fun r => w r && (C.outputs r).oConst))
                 (xorSum m (fun r => w r && xorSum n (fun i => (C.outputs r).oIn i && x i))))
            (xorSum m (fun r => w r && xorSum m (fun j => (C.outputs r).oGate j && evalGates C x j))) := by
      rw [← xorSum_xor, ← xorSum_xor]
      apply xorSum_congr; intro r
      rw [bool_and_xor_left, bool_and_xor_left, bool_xor_assoc]
    rw [hsplit]
    have h1 : xorSum m (fun r => w r && xorSum n (fun i => (C.outputs r).oIn i && x i)) =
        xorSum n (fun i => xorSum m (fun r => w r && (C.outputs r).oIn i) && x i) := by
      have ha : xorSum m (fun r => w r && xorSum n (fun i => (C.outputs r).oIn i && x i)) =
          xorSum m (fun r => xorSum n (fun i => (w r && (C.outputs r).oIn i) && x i)) := by
        apply xorSum_congr; intro r
        rw [← xorSum_and_left]
        apply xorSum_congr; intro i
        exact (bool_and_assoc _ _ _).symm
      rw [ha, xorSum_swap]
      apply xorSum_congr; intro i
      exact xorSum_and_right m (fun r => w r && (C.outputs r).oIn i) (x i)
    have h2 : xorSum m (fun r => w r && xorSum m (fun j => (C.outputs r).oGate j && evalGates C x j)) =
        xorSum m (fun j => mulVec MT w j && evalGates C x j) := by
      have hb : xorSum m (fun r => w r && xorSum m (fun j => (C.outputs r).oGate j && evalGates C x j)) =
          xorSum m (fun r => xorSum m (fun j => ((C.outputs r).oGate j && w r) && evalGates C x j)) := by
        apply xorSum_congr; intro r
        rw [← xorSum_and_left]
        apply xorSum_congr; intro j
        rw [← bool_and_assoc, bool_and_comm (w r) ((C.outputs r).oGate j)]
      rw [hb, xorSum_swap]
      apply xorSum_congr; intro j
      exact xorSum_and_right m (fun r => (C.outputs r).oGate j && w r) (evalGates C x j)
    rw [h1, h2]
  have hkerMT : ∀ w : BitString m, (∀ j : Fin m, mulVec MT w j = false) → ∀ r : Fin m, w r = false := by
    intro w hw
    apply hIndep w
    refine ⟨xorSum m (fun r => w r && (C.outputs r).oConst),
            fun i => xorSum m (fun r => w r && (C.outputs r).oIn i), fun x => ?_⟩
    dsimp only
    rw [hcomb w x]
    have hg0 : xorSum m (fun j => mulVec MT w j && evalGates C x j) = false := by
      refine Eq.trans (xorSum_congr ?_) (xorSum_zero m)
      intro j; rw [hw j]; rfl
    rw [hg0, bool_xor_false]
  have hsurjMT := f2_square_surjective_of_ker_trivial MT hkerMT
  let V : F2Matrix m m := fun j => Classical.choose (hsurjMT (unitBit j))
  have hV_spec : ∀ j : Fin m, mulVec MT (V j) = unitBit j :=
    fun j => Classical.choose_spec (hsurjMT (unitBit j))
  have hVM : ∀ x : BitString m, mulVec V (mulVec M x) = x := by
    intro x; funext j
    unfold mulVec
    have ha : xorSum m (fun r => V j r && xorSum m (fun t => M r t && x t)) =
        xorSum m (fun r => xorSum m (fun t => (M r t && V j r) && x t)) := by
      apply xorSum_congr; intro r
      rw [← xorSum_and_left]
      apply xorSum_congr; intro t
      rw [← bool_and_assoc, bool_and_comm (V j r) (M r t)]
    rw [ha, xorSum_swap]
    have hcongr : xorSum m (fun t => xorSum m (fun r => (M r t && V j r) && x t)) =
        xorSum m (fun t => decide (t = j) && x t) := by
      apply xorSum_congr; intro t
      rw [xorSum_and_right]
      have ht := congrFun (hV_spec j) t
      unfold mulVec MT unitBit at ht
      rw [ht]
    rw [hcongr, xorSum_decide_eq j x]
  have hkerM : ∀ x : BitString m, (∀ r : Fin m, mulVec M x r = false) → ∀ j : Fin m, x j = false := by
    intro x hx j
    have h0 : mulVec M x = zeroBit m := funext hx
    have hv := congrFun (hVM x) j
    rw [h0] at hv
    have hv0 : mulVec V (zeroBit m) j = false := by
      unfold mulVec zeroBit
      refine Eq.trans (xorSum_congr ?_) (xorSum_zero m); intro r; exact bool_and_false _
    rw [hv0] at hv
    exact hv.symm
  have hsurjM := f2_square_surjective_of_ker_trivial M hkerM
  have hspanV : ∀ u : Fin m → Bool,
      (∀ t : Fin m, xorSum m (fun r => u r && V t r) = false) → ∀ r : Fin m, u r = false := by
    intro u hu r
    obtain ⟨x, hx⟩ := hsurjM u
    have hx0 : ∀ t : Fin m, x t = false := by
      intro t
      have hvt := congrFun (hVM x) t
      rw [hx] at hvt
      rw [← hvt]
      unfold mulVec
      have hc : xorSum m (fun q => V t q && u q) = xorSum m (fun q => u q && V t q) := by
        apply xorSum_congr; intro q; exact bool_and_comm _ _
      rw [hc, hu t]
    have hr := congrFun hx r
    rw [← hr]
    unfold mulVec
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero m)
    intro t; rw [hx0 t, bool_and_false]
  have hgate_span : ∀ j : Fin m, ∃ A : BitString n → Bool, IsAffine A ∧
      ∀ x : BitString n, evalGates C x j = xor (xorSum m (fun r => V j r && F r x)) (A x) := by
    intro j
    let A : BitString n → Bool := fun x =>
      xor (xorSum m (fun r => V j r && (C.outputs r).oConst))
          (xorSum n (fun i => xorSum m (fun r => V j r && (C.outputs r).oIn i) && x i))
    refine ⟨A, ⟨_, _, fun _ => rfl⟩, fun x => ?_⟩
    have h := hcomb (V j) x
    have hunit : xorSum m (fun t => mulVec MT (V j) t && evalGates C x t) = evalGates C x j := by
      have hc : xorSum m (fun t => mulVec MT (V j) t && evalGates C x t) =
          xorSum m (fun t => decide (t = j) && evalGates C x t) := by
        apply xorSum_congr; intro t
        rw [congrFun (hV_spec j) t]; rfl
      rw [hc, xorSum_decide_eq j (evalGates C x)]
    rw [hunit] at h
    change evalGates C x j = xor (xorSum m (fun r => V j r && F r x)) (A x)
    rw [h]
    dsimp only [A]
    rw [bool_xor_comm, bool_xor_cancel_left]
  refine ⟨⟨V, hspanV, hgate_span⟩, fun j => ?_⟩
  obtain ⟨A, hA, hEq⟩ := hgate_span j
  have hq : IsQuad (fun x => xor (xorSum m (fun r => V j r && F r x)) (A x)) :=
    isQuad_xor (isQuad_xorSum (V j) F hQuad) (isQuad_of_isAffine hA)
  obtain ⟨Qj, hQj⟩ := hq
  refine ⟨Qj, fun x => ?_⟩
  dsimp only
  exact (hEq x).trans (hQj x)

/-- Main Theorem (`universal_m_gate_quadratic_rigidity_in_span`):
    For EVERY `n m : Nat`, EVERY `F : Fin m → BitString n → Bool` consisting of quadratics
    linearly independent modulo affine functions: if `HasMC F m` (an arbitrary-depth `m`-gate
    XOR-AND circuit computes `F`), then there exist `m` coefficient vectors
    `W : Fin m → Fin m → Bool` spanning all of `F_2^m` such that every linear combination
    `fun x => xorSum m (fun r => W t r && F r x)` satisfies `IsRankLe2Quad`. -/
theorem universal_m_gate_quadratic_rigidity_in_span {n m : Nat}
    {F : Fin m → BitString n → Bool}
    (hQuad : ∀ r : Fin m, IsQuad (F r)) (hIndep : LinIndepModAffine F)
    (hMC : HasMC F m) :
    ∃ W : Fin m → Fin m → Bool,
      (∀ u : Fin m → Bool,
        (∀ t : Fin m, xorSum m (fun r => u r && W t r) = false) → ∀ r, u r = false) ∧
      (∀ t : Fin m, IsRankLe2Quad (fun x => xorSum m (fun r => W t r && F r x))) := by
  obtain ⟨C, hC⟩ := hMC
  obtain ⟨⟨V, hspanV, hgate_span⟩, hgate_quad⟩ := full_dim_gates_in_span_and_quad hQuad hIndep C hC
  have hlhs_quad : ∀ t : Fin m, IsQuad (fun x => evalGateLhs C x t) := by
    intro t
    unfold evalGateLhs
    dsimp only
    apply isQuad_xor (isQuad_const _)
    apply isQuad_xor (isQuad_of_isAffine ⟨false, (C.gates t).lIn, fun _ => (bool_false_xor _).symm⟩)
    exact isQuad_xorSum (C.gates t).lPrev
      (fun p x => evalGates C x ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩)
      (fun p => hgate_quad ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩)
  have hrhs_quad : ∀ t : Fin m, IsQuad (fun x => evalGateRhs C x t) := by
    intro t
    unfold evalGateRhs
    dsimp only
    apply isQuad_xor (isQuad_const _)
    apply isQuad_xor (isQuad_of_isAffine ⟨false, (C.gates t).rIn, fun _ => (bool_false_xor _).symm⟩)
    exact isQuad_xorSum (C.gates t).rPrev
      (fun p x => evalGates C x ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩)
      (fun p => hgate_quad ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩)
  have hstep : ∀ t : Fin m, ∃ c1 c2 : Bool,
      IsRankLe2Quad (fun x =>
        xor (evalGates C x t)
            (xor (c1 && evalGateLhs C x t) (c2 && evalGateRhs C x t))) := by
    intro t
    have hprod_quad : IsQuad (fun x => evalGateLhs C x t && evalGateRhs C x t) := by
      obtain ⟨Qt, hQt⟩ := hgate_quad t
      refine ⟨Qt, fun x => ?_⟩
      dsimp only
      rw [← evalGates_eq C x t]
      exact hQt x
    obtain ⟨c1, c2, R, hR, hEq⟩ :=
      universal_quad_product_rigidity (fun x => evalGateLhs C x t) (fun x => evalGateRhs C x t)
        (hlhs_quad t) (hrhs_quad t) hprod_quad
    refine ⟨c1, c2, ?_⟩
    obtain ⟨a, b, c0, l, hrep⟩ := hR
    refine ⟨a, b, c0, l, fun x => ?_⟩
    dsimp only
    rw [evalGates_eq C x t, hEq x, bool_xor_comm _ (R x), bool_xor_cancel_right]
    exact hrep x
  let c1 : Fin m → Bool := fun t => Classical.choose (hstep t)
  let c2 : Fin m → Bool := fun t => Classical.choose (Classical.choose_spec (hstep t))
  have hc_spec : ∀ t : Fin m,
      IsRankLe2Quad (fun x =>
        xor (evalGates C x t)
            (xor (c1 t && evalGateLhs C x t) (c2 t && evalGateRhs C x t))) :=
    fun t => Classical.choose_spec (Classical.choose_spec (hstep t))
  let α : (t : Fin m) → Fin t.val → Bool := fun t p =>
    xor (c1 t && (C.gates t).lPrev p) (c2 t && (C.gates t).rPrev p)
  let W : Fin m → Fin m → Bool := fun t r =>
    xor (V t r) (xorSum t.val (fun p => α t p && V ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩ r))
  have hspanW : ∀ u : Fin m → Bool,
      (∀ t : Fin m, xorSum m (fun r => u r && W t r) = false) → ∀ r : Fin m, u r = false := by
    intro u hu
    apply hspanV u
    intro ⟨t, ht⟩
    induction t using Nat.strongRecOn with
    | ind t ih =>
      have hut := hu ⟨t, ht⟩
      dsimp only [W] at hut
      have hexp : xorSum m (fun r => u r &&
          xor (V ⟨t, ht⟩ r)
              (xorSum t (fun p => α ⟨t, ht⟩ p && V ⟨p.val, Nat.lt_trans p.isLt ht⟩ r))) =
          xor (xorSum m (fun r => u r && V ⟨t, ht⟩ r))
              (xorSum t (fun p => α ⟨t, ht⟩ p &&
                xorSum m (fun r => u r && V ⟨p.val, Nat.lt_trans p.isLt ht⟩ r))) := by
        have h1 : xorSum m (fun r => u r &&
            xor (V ⟨t, ht⟩ r)
                (xorSum t (fun p => α ⟨t, ht⟩ p && V ⟨p.val, Nat.lt_trans p.isLt ht⟩ r))) =
            xor (xorSum m (fun r => u r && V ⟨t, ht⟩ r))
                (xorSum m (fun r => u r &&
                  xorSum t (fun p => α ⟨t, ht⟩ p && V ⟨p.val, Nat.lt_trans p.isLt ht⟩ r))) := by
          rw [← xorSum_xor]; apply xorSum_congr; intro r; exact bool_and_xor_left _ _ _
        rw [h1]
        congr 1
        have h2 : xorSum m (fun r => u r &&
            xorSum t (fun p => α ⟨t, ht⟩ p && V ⟨p.val, Nat.lt_trans p.isLt ht⟩ r)) =
            xorSum m (fun r => xorSum t (fun p => α ⟨t, ht⟩ p && (u r && V ⟨p.val, Nat.lt_trans p.isLt ht⟩ r))) := by
          apply xorSum_congr; intro r
          rw [← xorSum_and_left]
          apply xorSum_congr; intro p
          cases u r <;> cases α ⟨t, ht⟩ p <;> cases V ⟨p.val, Nat.lt_trans p.isLt ht⟩ r <;> rfl
        rw [h2, xorSum_swap]
        apply xorSum_congr; intro p
        exact xorSum_and_left m (α ⟨t, ht⟩ p) (fun r => u r && V ⟨p.val, Nat.lt_trans p.isLt ht⟩ r)
      rw [hexp] at hut
      have hzero : xorSum t (fun p => α ⟨t, ht⟩ p &&
          xorSum m (fun r => u r && V ⟨p.val, Nat.lt_trans p.isLt ht⟩ r)) = false := by
        refine Eq.trans (xorSum_congr ?_) (xorSum_zero t)
        intro p
        rw [ih p.val p.isLt (Nat.lt_trans p.isLt ht), bool_and_false]
      rw [hzero, bool_xor_false] at hut
      exact hut
  let A_gate : Fin m → BitString n → Bool := fun j => Classical.choose (hgate_span j)
  have hA_aff : ∀ j : Fin m, IsAffine (A_gate j) := fun j => (Classical.choose_spec (hgate_span j)).1
  have hA_eq : ∀ j : Fin m, ∀ x : BitString n,
      evalGates C x j = xor (xorSum m (fun r => V j r && F r x)) (A_gate j x) :=
    fun j => (Classical.choose_spec (hgate_span j)).2
  have hW_r2 : ∀ t : Fin m, IsRankLe2Quad (fun x => xorSum m (fun r => W t r && F r x)) := by
    intro t
    let B : BitString n → Bool := fun x =>
      xor (A_gate t x)
          (xor (xorSum t.val (fun p => α t p && A_gate ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩ x))
               (xor (c1 t && xor (C.gates t).lConst (xorSum n (fun i => (C.gates t).lIn i && x i)))
                    (c2 t && xor (C.gates t).rConst (xorSum n (fun i => (C.gates t).rIn i && x i)))))
    have hB_aff : IsAffine B := by
      apply isAffine_xor (hA_aff t)
      apply isAffine_xor
      · exact isAffine_xorSum (α t)
          (fun p => A_gate ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩)
          (fun p => hA_aff ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩)
      · apply isAffine_xor
        · exact isAffine_and_const (c1 t) ⟨(C.gates t).lConst, (C.gates t).lIn, fun _ => rfl⟩
        · exact isAffine_and_const (c2 t) ⟨(C.gates t).rConst, (C.gates t).rIn, fun _ => rfl⟩
    have hW_eq : ∀ x : BitString n,
        xorSum m (fun r => W t r && F r x) =
        xor (xor (evalGates C x t) (xor (c1 t && evalGateLhs C x t) (c2 t && evalGateRhs C x t))) (B x) := by
      intro x
      have hWF : xorSum m (fun r => W t r && F r x) =
          xor (xorSum m (fun r => V t r && F r x))
              (xorSum t.val (fun p => α t p &&
                xorSum m (fun r => V ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩ r && F r x))) := by
        dsimp only [W]
        have h1 : xorSum m (fun r => xor (V t r) (xorSum t.val (fun p => α t p && V ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩ r)) && F r x) =
            xor (xorSum m (fun r => V t r && F r x))
                (xorSum m (fun r => xorSum t.val (fun p => α t p && V ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩ r) && F r x)) := by
          rw [← xorSum_xor]; apply xorSum_congr; intro r; exact bool_and_xor_right _ _ _
        rw [h1]
        congr 1
        have h2 : xorSum m (fun r => xorSum t.val (fun p => α t p && V ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩ r) && F r x) =
            xorSum m (fun r => xorSum t.val (fun p => α t p && (V ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩ r && F r x))) := by
          apply xorSum_congr; intro r
          rw [← xorSum_and_right]
          apply xorSum_congr; intro p
          exact bool_and_assoc _ _ _
        rw [h2, xorSum_swap]
        apply xorSum_congr; intro p
        exact xorSum_and_left m (α t p) (fun r => V ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩ r && F r x)
      have hVF_eq : ∀ j : Fin m,
          xorSum m (fun r => V j r && F r x) = xor (evalGates C x j) (A_gate j x) := by
        intro j
        rw [hA_eq j x, bool_xor_cancel_right]
      rw [hWF, hVF_eq t]
      have hprev_sum : xorSum t.val (fun p => α t p && xorSum m (fun r => V ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩ r && F r x)) =
          xor (xorSum t.val (fun p => α t p && evalGates C x ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩))
              (xorSum t.val (fun p => α t p && A_gate ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩ x)) := by
        rw [← xorSum_xor]
        apply xorSum_congr; intro p
        rw [hVF_eq ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩, bool_and_xor_left]
      rw [hprev_sum]
      have hα_prev : xorSum t.val (fun p => α t p && evalGates C x ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩) =
          xor (c1 t && xorSum t.val (fun p => (C.gates t).lPrev p && evalGates C x ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩))
              (c2 t && xorSum t.val (fun p => (C.gates t).rPrev p && evalGates C x ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩)) := by
        dsimp only [α]
        rw [← xorSum_scale_left, ← xorSum_scale_left, ← xorSum_xor]
        apply xorSum_congr; intro p
        exact bool_and_xor_right _ _ _
      have hLexp : (c1 t && evalGateLhs C x t) =
          xor (c1 t && xor (C.gates t).lConst (xorSum n (fun i => (C.gates t).lIn i && x i)))
              (c1 t && xorSum t.val (fun p => (C.gates t).lPrev p && evalGates C x ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩)) := by
        unfold evalGateLhs
        dsimp only
        rw [← bool_xor_assoc, bool_and_xor_left]
      have hRexp : (c2 t && evalGateRhs C x t) =
          xor (c2 t && xor (C.gates t).rConst (xorSum n (fun i => (C.gates t).rIn i && x i)))
              (c2 t && xorSum t.val (fun p => (C.gates t).rPrev p && evalGates C x ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩)) := by
        unfold evalGateRhs
        dsimp only
        rw [← bool_xor_assoc, bool_and_xor_left]
      rw [hα_prev, hLexp, hRexp]
      dsimp only [B]
      generalize evalGates C x t = GT
      generalize A_gate t x = AT
      generalize (c1 t && xor (C.gates t).lConst (xorSum n (fun i => (C.gates t).lIn i && x i))) = Laff
      generalize (c1 t && xorSum t.val (fun p => (C.gates t).lPrev p && evalGates C x ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩)) = Lprev
      generalize (c2 t && xor (C.gates t).rConst (xorSum n (fun i => (C.gates t).rIn i && x i))) = Raff
      generalize (c2 t && xorSum t.val (fun p => (C.gates t).rPrev p && evalGates C x ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩)) = Rprev
      generalize xorSum t.val (fun p => α t p && A_gate ⟨p.val, Nat.lt_trans p.isLt t.isLt⟩ x) = Aprev
      cases GT <;> cases AT <;> cases Laff <;> cases Lprev <;> cases Raff <;> cases Rprev <;> cases Aprev <;> rfl
    have hr2 := isRankLe2Quad_xor_affine (hc_spec t) hB_aff
    obtain ⟨a, b, c0, l, hrep⟩ := hr2
    refine ⟨a, b, c0, l, fun x => ?_⟩
    dsimp only
    exact (hW_eq x).trans (hrep x)
  exact ⟨W, hspanW, hW_r2⟩

/-- Immediate usable contrapositive (`mc_gt_of_dual_blocks_rank2`):
    If `F` consists of `m` quadratics linearly independent modulo affine functions, and a
    nonzero dual vector `u : Fin m → Bool` certifies that NO linear combination `w · F` with
    `u · w = true` is `IsRankLe2Quad`, then `¬ HasMC F m` (so `MC(F) ≥ m + 1`). -/
theorem mc_gt_of_dual_blocks_rank2 {n m : Nat}
    {F : Fin m → BitString n → Bool}
    (hQuad : ∀ r : Fin m, IsQuad (F r)) (hIndep : LinIndepModAffine F)
    (u : Fin m → Bool) (hu : ∃ r0 : Fin m, u r0 = true)
    (hblock : ∀ w : Fin m → Bool,
      xorSum m (fun r => u r && w r) = true →
      ¬ IsRankLe2Quad (fun x => xorSum m (fun r => w r && F r x))) :
    ¬ HasMC F m := by
  intro hMC
  obtain ⟨W, hspanW, hWr2⟩ := universal_m_gate_quadratic_rigidity_in_span hQuad hIndep hMC
  cases hfind : findFin m (fun t => xorSum m (fun r => u r && W t r)) with
  | some t =>
    have ht : xorSum m (fun r => u r && W t r) = true := findFin_some hfind
    exact hblock (W t) ht (hWr2 t)
  | none =>
    have hall0 : ∀ t : Fin m, xorSum m (fun r => u r && W t r) = false := findFin_none hfind
    obtain ⟨r0, hr0⟩ := hu
    have hu0 := hspanW u hall0 r0
    rw [hr0] at hu0
    cases hu0

/-- Convenience linear combination of `QuadPoly n` tuples for Phase 2 (`altMat` rank blocking). -/
def combQuadPoly {n m : Nat} (w : Fin m → Bool) (Q : Fin m → QuadPoly n) : QuadPoly n where
  const := xorSum m (fun r => w r && (Q r).const)
  lin := fun i => xorSum m (fun r => w r && (Q r).lin i)
  quad := fun i j => xorSum m (fun r => w r && (Q r).quad i j)

theorem evalQuad_combQuadPoly {n m : Nat} (w : Fin m → Bool) (Q : Fin m → QuadPoly n) (x : BitString n) :
    evalQuad (combQuadPoly w Q) x = xorSum m (fun r => w r && evalQuad (Q r) x) := by
  unfold evalQuad combQuadPoly
  dsimp only
  have hl : xorSum n (fun i => xorSum m (fun r => w r && (Q r).lin i) && x i) =
      xorSum m (fun r => w r && xorSum n (fun i => (Q r).lin i && x i)) := by
    have ha : xorSum n (fun i => xorSum m (fun r => w r && (Q r).lin i) && x i) =
        xorSum n (fun i => xorSum m (fun r => w r && ((Q r).lin i && x i))) := by
      apply xorSum_congr; intro i
      rw [← xorSum_and_right]
      apply xorSum_congr; intro r
      exact bool_and_assoc _ _ _
    rw [ha, xorSum_swap]
    apply xorSum_congr; intro r
    exact xorSum_and_left n (w r) (fun i => (Q r).lin i && x i)
  have hq : xorSum n (fun i => xorSum n (fun j =>
        if i.val < j.val then xorSum m (fun r => w r && (Q r).quad i j) && (x i && x j) else false)) =
      xorSum m (fun r => w r && xorSum n (fun i => xorSum n (fun j =>
        if i.val < j.val then (Q r).quad i j && (x i && x j) else false))) := by
    have ha : xorSum n (fun i => xorSum n (fun j =>
          if i.val < j.val then xorSum m (fun r => w r && (Q r).quad i j) && (x i && x j) else false)) =
        xorSum n (fun i => xorSum m (fun r => w r && xorSum n (fun j =>
          if i.val < j.val then (Q r).quad i j && (x i && x j) else false))) := by
      apply xorSum_congr; intro i
      have hb : xorSum n (fun j =>
            if i.val < j.val then xorSum m (fun r => w r && (Q r).quad i j) && (x i && x j) else false) =
          xorSum n (fun j => xorSum m (fun r =>
            w r && (if i.val < j.val then (Q r).quad i j && (x i && x j) else false))) := by
        apply xorSum_congr; intro j
        by_cases hlt : i.val < j.val
        · simp only [hlt, ↓reduceIte]
          rw [← xorSum_and_right]
          apply xorSum_congr; intro r
          exact bool_and_assoc _ _ _
        · simp only [hlt, ↓reduceIte]
          refine Eq.trans (xorSum_zero m).symm (xorSum_congr ?_)
          intro r; exact (bool_and_false _).symm
      rw [hb, xorSum_swap]
      apply xorSum_congr; intro r
      exact xorSum_and_left n (w r) _
    rw [ha, xorSum_swap]
    apply xorSum_congr; intro r
    exact xorSum_and_left n (w r) _
  rw [hl, hq, ← xorSum_xor, ← xorSum_xor]
  apply xorSum_congr; intro r
  rw [← bool_and_xor_left, ← bool_and_xor_left]

/-- Direct `altMat` rank-blocking corollary for Phase 2 (`MM2x2LowerBound.lean`):
    If `Q : Fin m → QuadPoly n` represents linearly independent quadratics modulo affine
    functions and a nonzero dual vector `u` forces `¬ HasF2Factor (altMat (combQuadPoly w Q)) 2`
    for every `w` with `u · w = true`, then `¬ HasMC (fun r => evalQuad (Q r)) m`. -/
theorem mc_gt_of_dual_blocks_altMat_rank2 {n m : Nat}
    (Q : Fin m → QuadPoly n)
    (hIndep : LinIndepModAffine (fun r => evalQuad (Q r)))
    (u : Fin m → Bool) (hu : ∃ r0 : Fin m, u r0 = true)
    (hblock : ∀ w : Fin m → Bool,
      xorSum m (fun r => u r && w r) = true →
      ¬ HasF2Factor (altMat (combQuadPoly w Q)) 2) :
    ¬ HasMC (fun r => evalQuad (Q r)) m := by
  apply mc_gt_of_dual_blocks_rank2 (fun r => ⟨Q r, fun _ => rfl⟩) hIndep u hu
  intro w hw hr2
  apply hblock w hw
  apply isRankLe2Quad_altMat_rank_le_2 (combQuadPoly w Q)
  obtain ⟨a, b, c, l, hrep⟩ := hr2
  refine ⟨a, b, c, l, fun x => ?_⟩
  rw [evalQuad_combQuadPoly w Q x]
  exact hrep x

end QuadraticRigidity.DicksonAndQuad
