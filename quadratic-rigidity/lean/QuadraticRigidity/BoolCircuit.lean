import QuadraticRigidity.Prelims

/-!
# Unrestricted Arbitrary-Depth Boolean XOR-AND Circuit Model

Machine-checked arbitrary-depth multiplicative complexity (`MC`) model over `F_2`
and fundamental invariance and gate-elimination theorems, using only the Lean 4 core
kernel (`Init`, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).

## Main Definitions & Theorems
1. `AndGateSpec`, `OutSpec`, `BoolCircuit`, `evalGates`, `evalCircuit`, `Computes`, `HasMC`:
   Completely unrestricted arbitrary-depth XOR-AND-1 straight-line program model.
2. `IsAffine`, `AffineMap`, `evalAffine`, `setCoord`: Affine predicates, pullbacks,
   and single-coordinate updates.
3. `mc_zero_iff_all_affine`: `HasMC F 0 ↔ ∀ r, IsAffine (F r)`.
4. `mc_monotone`: `HasMC F k → k ≤ k' → HasMC F k'`.
5. `mc_affine_shift`: Adding affine functions to outputs preserves `HasMC · k`.
6. `mc_output_linear_map`: Applying any `F_2`-linear map to outputs preserves `HasMC · k`.
7. `mc_input_affine_pullback`: Pulling back inputs along any `AffineMap` preserves `HasMC · k`.
8. `mc_first_gate_hyperplane_elim`: Eliminating the first AND gate along any of the three
   non-trivial linear forms `{u, v, u ⊕ v}` reduces `HasMC F (k + 1)` to `HasMC · k`.
9. `mc_nonlinear_var_elim`: Eliminating the earliest AND gate reading a nonlinear coordinate `v`
   via affine-of-earlier-gates substitution `x_v := ψ(x)` reduces `HasMC F (k + 1)` to `HasMC · k`.
10. TDD unit tests: `test_mc_single_and`, `test_mc_const_zero`.
-/

namespace QuadraticRigidity.BoolCircuit

open QuadraticRigidity.Prelims

/-! ## Section 1: Auxiliary `F_2` Boolean and `xorSum` Lemmas -/

theorem bool_xor_self (a : Bool) : xor a a = false := by
  cases a <;> rfl

theorem bool_xor_cancel_left (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

theorem bool_xor_cancel_right (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem bool_and_self (a : Bool) : (a && a) = a := by
  cases a <;> rfl

theorem bool_and_comm (a b : Bool) : (a && b) = (b && a) := by
  cases a <;> cases b <;> rfl

theorem bool_and_false (a : Bool) : (a && false) = false := by
  cases a <;> rfl

theorem bool_false_and (a : Bool) : (false && a) = false := by
  cases a <;> rfl

theorem bool_and_true (a : Bool) : (a && true) = a := by
  cases a <;> rfl

theorem bool_true_and (a : Bool) : (true && a) = a := by
  cases a <;> rfl

theorem bool_and_xor_same (c1 c2 z : Bool) :
    (xor c1 z && xor c2 z) = xor (c1 && c2) (decide (c1 = c2) && z) := by
  cases c1 <;> cases c2 <;> cases z <;> rfl

theorem xorSum_scale_left {n : Nat} (c : Bool) (a x : Fin n → Bool) :
    xorSum n (fun i => (c && a i) && x i) = (c && xorSum n (fun i => a i && x i)) := by
  rw [← xorSum_and_left]
  apply xorSum_congr
  intro i
  exact bool_and_assoc c (a i) (x i)

theorem xorSum_scale_right {n : Nat} (c : Bool) (a x : Fin n → Bool) :
    xorSum n (fun i => (a i && c) && x i) = (xorSum n (fun i => a i && x i) && c) := by
  rw [← xorSum_and_right]
  apply xorSum_congr
  intro i
  rw [bool_and_assoc, bool_and_comm c (x i), ← bool_and_assoc]

/-- Extract the `0`-th term from the front of `xorSum (k + 1) f`. -/
theorem xorSum_succ_front : ∀ (k : Nat) (f : Fin (k + 1) → Bool),
    xorSum (k + 1) f =
      xor (f ⟨0, Nat.zero_lt_succ k⟩)
          (xorSum k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
  | 0, f => by
    simp only [xorSum, bool_false_xor, bool_xor_false]
  | k + 1, f => by
    change xor (xorSum (k + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
               (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
           xor (f ⟨0, Nat.zero_lt_succ (k + 1)⟩)
               (xor (xorSum k (fun i => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩))
                    (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩))
    rw [xorSum_succ_front k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    rw [bool_xor_assoc]

/-- Split out a single coordinate `v` from `xorSum n f`. -/
theorem xorSum_split_at {n : Nat} (v : Fin n) (f : Fin n → Bool) :
    xorSum n f = xor (f v) (xorSum n (fun i => if i = v then false else f i)) := by
  have hdiff : xor (xorSum n f) (xorSum n (fun i => if i = v then false else f i)) = f v := by
    rw [← xorSum_xor]
    have hcongr : xorSum n (fun i => xor (f i) (if i = v then false else f i)) =
        xorSum n (fun i => if i = v then f v else false) := by
      apply xorSum_congr
      intro i
      by_cases hi : i = v
      · subst hi
        simp
      · simp [hi]
    rw [hcongr]
    exact xorSum_single_true v (f v)
  have h := congrArg (fun b => xor b (xorSum n (fun i => if i = v then false else f i))) hdiff
  dsimp only at h
  rw [bool_xor_cancel_right] at h
  exact h

/-- Truncating an `xorSum` when trailing terms are all `false`. -/
theorem xorSum_eq_prefix : ∀ {k k' : Nat} (hle : k ≤ k') (f : Fin k' → Bool),
    (∀ j : Fin k', k ≤ j.val → f j = false) →
    xorSum k' f = xorSum k (fun j => f ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩)
  | k, 0, hle, f, _ => by
    have hk : k = 0 := by omega
    subst hk
    rfl
  | k, k' + 1, hle, f, htail => by
    by_cases hlt : k ≤ k'
    · change xor (xorSum k' (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
                 (f ⟨k', Nat.lt_succ_self k'⟩) = _
      have hlast : f ⟨k', Nat.lt_succ_self k'⟩ = false :=
        htail ⟨k', Nat.lt_succ_self k'⟩ hlt
      rw [hlast, bool_xor_false]
      exact xorSum_eq_prefix hlt (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j hj => htail ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hj)
    · have hk : k = k' + 1 := by omega
      subst hk
      apply xorSum_congr
      intro j
      rfl

/-- Skipping a single index `j0` in `Fin (k + 1)` when `f j0 = false`. -/
def skipIdx {k : Nat} (j0 : Fin (k + 1)) (q : Fin k) : Fin (k + 1) :=
  if q.val < j0.val then
    ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
  else
    ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩

theorem xorSum_skip_false : ∀ {k : Nat} (j0 : Fin (k + 1)) (f : Fin (k + 1) → Bool),
    f j0 = false →
    xorSum (k + 1) f = xorSum k (fun q => f (skipIdx j0 q))
  | 0, j0, f, hf => by
    have hj : j0 = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hj
    simp only [xorSum, bool_false_xor, hf]
  | k + 1, j0, f, hf => by
    by_cases hlast : j0.val = k + 1
    · have hj : j0 = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hlast
      subst hj
      change xor (xorSum (k + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                 (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
             xorSum (k + 1) (fun q => f (skipIdx ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ q))
      rw [hf, bool_xor_false]
      apply xorSum_congr
      intro q
      unfold skipIdx
      have hlt : q.val < k + 1 := q.isLt
      simp [hlt]
    · have hjlt : j0.val < k + 1 := by omega
      let j0' : Fin (k + 1) := ⟨j0.val, hjlt⟩
      let f' : Fin (k + 1) → Bool := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hf' : f' j0' = false := hf
      have hih := xorSum_skip_false j0' f' hf'
      change xor (xorSum (k + 1) f') (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
             xor (xorSum k (fun q => f (skipIdx j0 ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩)))
                 (f (skipIdx j0 ⟨k, Nat.lt_succ_self k⟩))
      rw [hih]
      have hskip_last : skipIdx j0 ⟨k, Nat.lt_succ_self k⟩ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
        apply Fin.ext
        unfold skipIdx
        have hnot : ¬ (k < j0.val) := by omega
        simp [hnot]
      rw [hskip_last]
      congr 1
      apply xorSum_congr
      intro q
      have hskip_eq : (⟨(skipIdx j0' q).val, Nat.lt_succ_of_lt (skipIdx j0' q).isLt⟩ : Fin (k + 2)) =
          skipIdx j0 ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ := by
        apply Fin.ext
        unfold skipIdx
        dsimp only [j0']
        by_cases hq : q.val < j0.val <;> simp [hq]
      exact congrArg f hskip_eq

/-- Unit vector `e_i` in `BitString n`. -/
def unitBit {n : Nat} (i : Fin n) : BitString n :=
  fun t => decide (t = i)

/-- Zero vector `0` in `BitString n`. -/
def zeroBit (n : Nat) : BitString n :=
  fun _ => false

/-- Update coordinate `v` of `x : BitString n` to `val : Bool`. -/
def setCoord {n : Nat} (x : BitString n) (v : Fin n) (val : Bool) : BitString n :=
  fun i => if i = v then val else x i

theorem setCoord_self {n : Nat} (x : BitString n) (v : Fin n) (val : Bool) :
    setCoord x v val v = val := by
  simp [setCoord]

theorem setCoord_ne {n : Nat} (x : BitString n) (v i : Fin n) (val : Bool) (h : i ≠ v) :
    setCoord x v val i = x i := by
  simp [setCoord, h]

theorem setCoord_idem {n : Nat} (x : BitString n) (v : Fin n) (val1 val2 : Bool) :
    setCoord (setCoord x v val1) v val2 = setCoord x v val2 := by
  funext i
  by_cases hi : i = v
  · subst hi; simp [setCoord]
  · simp [setCoord, hi]

theorem setCoord_same {n : Nat} (x : BitString n) (v : Fin n) :
    setCoord x v (x v) = x := by
  funext i
  by_cases hi : i = v
  · subst hi; simp [setCoord]
  · simp [setCoord, hi]

/-- Find the SMALLEST index in `Fin n` satisfying a Boolean predicate `p`. -/
def findMinFin : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, p =>
    match findMinFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
    | some i => some ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    | none =>
      if p ⟨n, Nat.lt_succ_self n⟩ then
        some ⟨n, Nat.lt_succ_self n⟩
      else
        none

theorem findMinFin_none : ∀ {n : Nat} {p : Fin n → Bool},
    findMinFin n p = none → ∀ i : Fin n, p i = false
  | 0, _, _, i => Fin.elim0 i
  | n + 1, p, h, i => by
    simp only [findMinFin] at h
    cases hrec : findMinFin n (fun q => p ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) with
    | some _ => rw [hrec] at h; cases h
    | none =>
      rw [hrec] at h
      cases hlast : p ⟨n, Nat.lt_succ_self n⟩
      · by_cases hi : i.val < n
        · exact findMinFin_none (n := n) hrec ⟨i.val, hi⟩
        · have hiv : i.val = n := by have := i.isLt; omega
          have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hiv
          rw [heq, hlast]
      · rw [hlast] at h
        simp at h

theorem findMinFin_some : ∀ {n : Nat} {p : Fin n → Bool} {j : Fin n},
    findMinFin n p = some j →
    p j = true ∧ ∀ i : Fin n, i.val < j.val → p i = false
  | 0, _, _, h => by cases h
  | n + 1, p, j, h => by
    simp only [findMinFin] at h
    cases hrec : findMinFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
    | some j' =>
      rw [hrec] at h
      cases h
      obtain ⟨hp, hmin⟩ := findMinFin_some (n := n) hrec
      refine ⟨hp, fun i hi => ?_⟩
      have hilt : i.val < n := Nat.lt_trans hi j'.isLt
      exact hmin ⟨i.val, hilt⟩ hi
    | none =>
      rw [hrec] at h
      cases hlast : p ⟨n, Nat.lt_succ_self n⟩
      · rw [hlast] at h
        simp at h
      · rw [hlast] at h
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨hlast, fun i hi => ?_⟩
        exact findMinFin_none (n := n) hrec ⟨i.val, hi⟩

/-! ## Section 2: Unrestricted Arbitrary-Depth Boolean XOR-AND Circuit Model -/

/-- Specification of the `j`-th AND gate in an `n`-input XOR-AND-1 straight-line program.
    Both input wires may be arbitrary affine combinations of `1`, all `n` input bits,
    and all `j` strictly earlier AND gates. -/
structure AndGateSpec (n j : Nat) where
  lConst : Bool
  lIn : Fin n → Bool
  lPrev : Fin j → Bool
  rConst : Bool
  rIn : Fin n → Bool
  rPrev : Fin j → Bool

/-- Specification of an output wire as an arbitrary affine combination of `1`,
    all `n` input bits, and all `k` AND gates. -/
structure OutSpec (n k : Nat) where
  oConst : Bool
  oIn : Fin n → Bool
  oGate : Fin k → Bool

/-- Unrestricted arbitrary-depth `n`-input, `m`-output Boolean circuit with `k` AND gates. -/
structure BoolCircuit (n m k : Nat) where
  gates : (j : Fin k) → AndGateSpec n j.val
  outputs : Fin m → OutSpec n k

/-- Evaluate the first `t ≤ k` AND gates of `C` on input `x` by structural recursion on `t`. -/
def evalGatesPrefix {n m k : Nat} (C : BoolCircuit n m k) (x : BitString n) :
    (t : Nat) → t ≤ k → Fin t → Bool
  | 0, _, i => Fin.elim0 i
  | t + 1, ht, i =>
    let prev := evalGatesPrefix C x t (Nat.le_of_succ_le ht)
    if hlt : i.val < t then
      prev ⟨i.val, hlt⟩
    else
      let g := C.gates ⟨t, ht⟩
      let lhs := xor g.lConst (xor (xorSum n (fun idx => g.lIn idx && x idx))
                                   (xorSum t (fun p => g.lPrev p && prev p)))
      let rhs := xor g.rConst (xor (xorSum n (fun idx => g.rIn idx && x idx))
                                   (xorSum t (fun p => g.rPrev p && prev p)))
      lhs && rhs

/-- Evaluate all `k` AND gates of `C` on input `x`. -/
def evalGates {n m k : Nat} (C : BoolCircuit n m k) (x : BitString n) : Fin k → Bool :=
  evalGatesPrefix C x k (Nat.le_refl k)

theorem evalGatesPrefix_congr_gates {n m1 m2 k : Nat}
    (C1 : BoolCircuit n m1 k) (C2 : BoolCircuit n m2 k)
    (hg : C1.gates = C2.gates) (x : BitString n) :
    ∀ (t : Nat) (ht : t ≤ k),
      evalGatesPrefix C1 x t ht = evalGatesPrefix C2 x t ht
  | 0, _ => by funext i; exact Fin.elim0 i
  | t + 1, ht => by
    funext i
    simp only [evalGatesPrefix]
    have hih := evalGatesPrefix_congr_gates C1 C2 hg x t (Nat.le_of_succ_le ht)
    rw [hih, hg]

theorem evalGates_congr_gates {n m1 m2 k : Nat}
    (C1 : BoolCircuit n m1 k) (C2 : BoolCircuit n m2 k)
    (hg : C1.gates = C2.gates) (x : BitString n) :
    evalGates C1 x = evalGates C2 x :=
  evalGatesPrefix_congr_gates C1 C2 hg x k (Nat.le_refl k)

theorem evalGatesPrefix_agree {n m k : Nat} (C : BoolCircuit n m k) (x : BitString n) :
    ∀ {t1 t2 : Nat} (h12 : t1 ≤ t2) (ht2 : t2 ≤ k) (j : Fin t1),
      evalGatesPrefix C x t2 ht2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt h12⟩ =
      evalGatesPrefix C x t1 (Nat.le_trans h12 ht2) j
  | t1, 0, h12, _, j => by
    have ht1 : t1 = 0 := by omega
    subst ht1
    exact Fin.elim0 j
  | t1, t2 + 1, h12, ht2, j => by
    by_cases hlt : t1 ≤ t2
    · simp only [evalGatesPrefix]
      have hj : j.val < t2 := Nat.lt_of_lt_of_le j.isLt hlt
      simp only [hj, ↓reduceDIte]
      exact evalGatesPrefix_agree C x hlt (Nat.le_of_succ_le ht2) j
    · have heq : t1 = t2 + 1 := by omega
      subst heq
      rfl

/-- Left wire value of gate `j` on input `x`. -/
def evalGateLhs {n m k : Nat} (C : BoolCircuit n m k) (x : BitString n) (j : Fin k) : Bool :=
  let g := C.gates j
  xor g.lConst
    (xor (xorSum n (fun i => g.lIn i && x i))
         (xorSum j.val (fun p => g.lPrev p && evalGates C x ⟨p.val, Nat.lt_trans p.isLt j.isLt⟩)))

/-- Right wire value of gate `j` on input `x`. -/
def evalGateRhs {n m k : Nat} (C : BoolCircuit n m k) (x : BitString n) (j : Fin k) : Bool :=
  let g := C.gates j
  xor g.rConst
    (xor (xorSum n (fun i => g.rIn i && x i))
         (xorSum j.val (fun p => g.rPrev p && evalGates C x ⟨p.val, Nat.lt_trans p.isLt j.isLt⟩)))

/-- Exact unfolding equation for `evalGates C x j`. -/
theorem evalGates_eq {n m k : Nat} (C : BoolCircuit n m k) (x : BitString n) (j : Fin k) :
    evalGates C x j = (evalGateLhs C x j && evalGateRhs C x j) := by
  have h1 : evalGates C x j =
      evalGatesPrefix C x (j.val + 1) j.isLt ⟨j.val, Nat.lt_succ_self j.val⟩ :=
    evalGatesPrefix_agree C x j.isLt (Nat.le_refl k) ⟨j.val, Nat.lt_succ_self j.val⟩
  rw [h1]
  simp only [evalGatesPrefix, Nat.lt_irrefl, ↓reduceDIte, evalGateLhs, evalGateRhs]
  have hprev : ∀ p : Fin j.val,
      evalGatesPrefix C x j.val (Nat.le_of_succ_le j.isLt) p =
      evalGates C x ⟨p.val, Nat.lt_trans p.isLt j.isLt⟩ := by
    intro p
    exact (evalGatesPrefix_agree C x (Nat.le_of_succ_le j.isLt) (Nat.le_refl k) p).symm
  have hL : xorSum j.val (fun p => (C.gates j).lPrev p &&
      evalGatesPrefix C x j.val (Nat.le_of_succ_le j.isLt) p) =
      xorSum j.val (fun p => (C.gates j).lPrev p &&
      evalGates C x ⟨p.val, Nat.lt_trans p.isLt j.isLt⟩) := by
    apply xorSum_congr
    intro p
    rw [hprev p]
  have hR : xorSum j.val (fun p => (C.gates j).rPrev p &&
      evalGatesPrefix C x j.val (Nat.le_of_succ_le j.isLt) p) =
      xorSum j.val (fun p => (C.gates j).rPrev p &&
      evalGates C x ⟨p.val, Nat.lt_trans p.isLt j.isLt⟩) := by
    apply xorSum_congr
    intro p
    rw [hprev p]
  rw [hL, hR]

/-- Evaluate all `m` outputs of `C` on input `x`. -/
def evalCircuit {n m k : Nat} (C : BoolCircuit n m k) (x : BitString n) : Fin m → Bool :=
  fun r =>
    let o := C.outputs r
    let g := evalGates C x
    xor o.oConst
      (xor (xorSum n (fun i => o.oIn i && x i))
           (xorSum k (fun j => o.oGate j && g j)))

/-- Circuit `C` computes the `m`-output Boolean function `F`. -/
def Computes {n m k : Nat} (C : BoolCircuit n m k) (F : Fin m → BitString n → Bool) : Prop :=
  ∀ x r, evalCircuit C x r = F r x

/-- `F` has multiplicative complexity at most `k` over `F_2` (unrestricted arbitrary depth). -/
def HasMC {n m : Nat} (F : Fin m → BitString n → Bool) (k : Nat) : Prop :=
  ∃ C : BoolCircuit n m k, Computes C F

/-- Predicate that a Boolean function `f : BitString n → Bool` is `F_2`-affine. -/
def IsAffine {n : Nat} (f : BitString n → Bool) : Prop :=
  ∃ (c : Bool) (a : Fin n → Bool), ∀ x, f x = xor c (xorSum n (fun i => a i && x i))

/-- Constructive extraction of the constant term and linear coefficients of an affine function. -/
theorem isAffine_canonical {n : Nat} {f : BitString n → Bool} (hf : IsAffine f) :
    ∀ x, f x = xor (f (zeroBit n))
                   (xorSum n (fun i => xor (f (zeroBit n)) (f (unitBit i)) && x i)) := by
  obtain ⟨c, a, hca⟩ := hf
  have hc : f (zeroBit n) = c := by
    rw [hca (zeroBit n)]
    have h0 : xorSum n (fun i => a i && zeroBit n i) = false := by
      refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
      intro i
      exact bool_and_false (a i)
    rw [h0, bool_xor_false]
  have ha : ∀ i : Fin n, xor (f (zeroBit n)) (f (unitBit i)) = a i := by
    intro i
    rw [hc, hca (unitBit i)]
    have hunit : xorSum n (fun t => a t && unitBit i t) = a i := by
      have hcongr : xorSum n (fun t => a t && unitBit i t) =
          xorSum n (fun t => decide (t = i) && a t) := by
        apply xorSum_congr
        intro t
        exact bool_and_comm (a t) (decide (t = i))
      rw [hcongr]
      exact xorSum_decide_eq i a
    rw [hunit, bool_xor_cancel_left]
  intro x
  rw [hca x]
  have hsum : xorSum n (fun i => a i && x i) =
      xorSum n (fun i => xor (f (zeroBit n)) (f (unitBit i)) && x i) := by
    apply xorSum_congr
    intro i
    rw [ha i]
  rw [hsum, hc]

/-- An affine map `y ↦ M y ⊕ c` from `BitString n'` to `BitString n`. -/
structure AffineMap (n' n : Nat) where
  c : Fin n → Bool
  M : F2Matrix n n'

/-- Evaluate an `AffineMap n' n` at `y : BitString n'`. -/
def evalAffine {n' n : Nat} (T : AffineMap n' n) (y : BitString n') : BitString n :=
  fun i => xor (T.c i) (xorSum n' (fun j => T.M i j && y j))

/-! ## Section 3: Fundamental Invariance & Gate-Elimination Theorems -/

/-- Zero-AND circuits compute exactly the tuples of affine functions. -/
theorem mc_zero_iff_all_affine {n m : Nat} (F : Fin m → BitString n → Bool) :
    HasMC F 0 ↔ ∀ r : Fin m, IsAffine (F r) := by
  constructor
  · rintro ⟨C, hC⟩ r
    refine ⟨(C.outputs r).oConst, (C.outputs r).oIn, fun x => ?_⟩
    rw [← hC x r]
    unfold evalCircuit
    simp only [xorSum, bool_xor_false]
  · intro hall
    let C : BoolCircuit n m 0 := {
      gates := fun j => Fin.elim0 j
      outputs := fun r => {
        oConst := F r (zeroBit n)
        oIn := fun i => xor (F r (zeroBit n)) (F r (unitBit i))
        oGate := fun j => Fin.elim0 j
      }
    }
    refine ⟨C, fun x r => ?_⟩
    unfold evalCircuit
    simp only [C, xorSum, bool_xor_false]
    exact (isAffine_canonical (hall r) x).symm

/-- Multiplicative complexity is monotone in the gate budget `k`. -/
theorem mc_monotone {n m k k' : Nat} {F : Fin m → BitString n → Bool}
    (hMC : HasMC F k) (hle : k ≤ k') : HasMC F k' := by
  obtain ⟨C, hC⟩ := hMC
  let zeroGate : (j : Nat) → AndGateSpec n j := fun _ => {
    lConst := false
    lIn := fun _ => false
    lPrev := fun _ => false
    rConst := false
    rIn := fun _ => false
    rPrev := fun _ => false
  }
  let C' : BoolCircuit n m k' := {
    gates := fun j =>
      if h : j.val < k then C.gates ⟨j.val, h⟩ else zeroGate j.val
    outputs := fun r => {
      oConst := (C.outputs r).oConst
      oIn := (C.outputs r).oIn
      oGate := fun j =>
        if h : j.val < k then (C.outputs r).oGate ⟨j.val, h⟩ else false
    }
  }
  have hgates : ∀ (x : BitString n) (j : Nat) (hj : j < k),
      evalGates C' x ⟨j, Nat.lt_of_lt_of_le hj hle⟩ = evalGates C x ⟨j, hj⟩ := by
    intro x j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      rw [evalGates_eq C' x ⟨j, Nat.lt_of_lt_of_le hj hle⟩, evalGates_eq C x ⟨j, hj⟩]
      unfold evalGateLhs evalGateRhs
      dsimp only
      have hgate_eq : C'.gates ⟨j, Nat.lt_of_lt_of_le hj hle⟩ = C.gates ⟨j, hj⟩ := by
        dsimp only [C']
        simp [hj]
      rw [hgate_eq]
      have hL : xorSum j (fun p => (C.gates ⟨j, hj⟩).lPrev p &&
          evalGates C' x ⟨p.val, Nat.lt_trans p.isLt (Nat.lt_of_lt_of_le hj hle)⟩) =
          xorSum j (fun p => (C.gates ⟨j, hj⟩).lPrev p &&
          evalGates C x ⟨p.val, Nat.lt_trans p.isLt hj⟩) := by
        apply xorSum_congr
        intro p
        rw [ih p.val p.isLt (Nat.lt_trans p.isLt hj)]
      have hR : xorSum j (fun p => (C.gates ⟨j, hj⟩).rPrev p &&
          evalGates C' x ⟨p.val, Nat.lt_trans p.isLt (Nat.lt_of_lt_of_le hj hle)⟩) =
          xorSum j (fun p => (C.gates ⟨j, hj⟩).rPrev p &&
          evalGates C x ⟨p.val, Nat.lt_trans p.isLt hj⟩) := by
        apply xorSum_congr
        intro p
        rw [ih p.val p.isLt (Nat.lt_trans p.isLt hj)]
      rw [hL, hR]
  refine ⟨C', fun x r => ?_⟩
  rw [← hC x r]
  unfold evalCircuit
  dsimp only
  have hout : (C'.outputs r).oConst = (C.outputs r).oConst ∧
              (C'.outputs r).oIn = (C.outputs r).oIn := ⟨rfl, rfl⟩
  rw [hout.1, hout.2]
  congr 2
  rw [xorSum_eq_prefix hle]
  · apply xorSum_congr
    intro j
    have hgj : (C'.outputs r).oGate ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ = (C.outputs r).oGate j := by
      dsimp only [C']; simp [j.isLt]
    rw [hgj, hgates x j.val j.isLt]
  · intro j hge
    have hnot : ¬ (j.val < k) := by omega
    dsimp only [C']
    simp [hnot]

/-- Adding an affine function to every output does not change multiplicative complexity. -/
theorem mc_affine_shift {n m k : Nat} {F A : Fin m → BitString n → Bool}
    (hA : ∀ r : Fin m, IsAffine (A r)) (hMC : HasMC F k) :
    HasMC (fun r x => xor (F r x) (A r x)) k := by
  obtain ⟨C, hC⟩ := hMC
  let cA : Fin m → Bool := fun r => A r (zeroBit n)
  let aA : Fin m → Fin n → Bool := fun r i => xor (A r (zeroBit n)) (A r (unitBit i))
  let C' : BoolCircuit n m k := {
    gates := C.gates
    outputs := fun r => {
      oConst := xor (C.outputs r).oConst (cA r)
      oIn := fun i => xor ((C.outputs r).oIn i) (aA r i)
      oGate := (C.outputs r).oGate
    }
  }
  have hgates : ∀ x, evalGates C' x = evalGates C x :=
    fun x => evalGates_congr_gates C' C rfl x
  refine ⟨C', fun x r => ?_⟩
  dsimp only
  rw [← hC x r, isAffine_canonical (hA r) x]
  unfold evalCircuit
  dsimp only
  rw [hgates x]
  have ho : (C'.outputs r).oConst = xor (C.outputs r).oConst (cA r) ∧
            (C'.outputs r).oIn = (fun i => xor ((C.outputs r).oIn i) (aA r i)) ∧
            (C'.outputs r).oGate = (C.outputs r).oGate := ⟨rfl, rfl, rfl⟩
  rw [ho.1, ho.2.1, ho.2.2]
  dsimp only [cA, aA]
  have hlin : xorSum n (fun i => xor ((C.outputs r).oIn i) (xor (A r (zeroBit n)) (A r (unitBit i))) && x i) =
      xor (xorSum n (fun i => (C.outputs r).oIn i && x i))
          (xorSum n (fun i => xor (A r (zeroBit n)) (A r (unitBit i)) && x i)) := by
    rw [← xorSum_xor]
    apply xorSum_congr
    intro i
    exact bool_and_xor_right _ _ _
  rw [hlin]
  generalize (C.outputs r).oConst = oc
  generalize A r (zeroBit n) = ac
  generalize xorSum n (fun i => (C.outputs r).oIn i && x i) = ol
  generalize xorSum n (fun i => xor ac (A r (unitBit i)) && x i) = al
  generalize xorSum k (fun j => (C.outputs r).oGate j && evalGates C x j) = og
  cases oc <;> cases ac <;> cases ol <;> cases al <;> cases og <;> rfl

/-- Applying an `F_2`-linear map to the outputs does not increase multiplicative complexity. -/
theorem mc_output_linear_map {n m m' k : Nat} (M : F2Matrix m' m)
    {F : Fin m → BitString n → Bool} (hMC : HasMC F k) :
    HasMC (fun r' x => xorSum m (fun r => M r' r && F r x)) k := by
  obtain ⟨C, hC⟩ := hMC
  let C' : BoolCircuit n m' k := {
    gates := C.gates
    outputs := fun r' => {
      oConst := xorSum m (fun r => M r' r && (C.outputs r).oConst)
      oIn := fun i => xorSum m (fun r => M r' r && (C.outputs r).oIn i)
      oGate := fun j => xorSum m (fun r => M r' r && (C.outputs r).oGate j)
    }
  }
  have hgates : ∀ x, evalGates C' x = evalGates C x :=
    fun x => evalGates_congr_gates C' C rfl x
  refine ⟨C', fun x r' => ?_⟩
  dsimp only
  unfold evalCircuit
  dsimp only
  rw [hgates x]
  have ho : (C'.outputs r').oConst = xorSum m (fun r => M r' r && (C.outputs r).oConst) ∧
            (C'.outputs r').oIn = (fun i => xorSum m (fun r => M r' r && (C.outputs r).oIn i)) ∧
            (C'.outputs r').oGate = (fun j => xorSum m (fun r => M r' r && (C.outputs r).oGate j)) :=
    ⟨rfl, rfl, rfl⟩
  rw [ho.1, ho.2.1, ho.2.2]
  have h1 : xorSum n (fun i => xorSum m (fun r => M r' r && (C.outputs r).oIn i) && x i) =
      xorSum m (fun r => M r' r && xorSum n (fun i => (C.outputs r).oIn i && x i)) := by
    have ha : xorSum n (fun i => xorSum m (fun r => M r' r && (C.outputs r).oIn i) && x i) =
        xorSum n (fun i => xorSum m (fun r => M r' r && ((C.outputs r).oIn i && x i))) := by
      apply xorSum_congr
      intro i
      rw [← xorSum_and_right]
      apply xorSum_congr
      intro r
      exact bool_and_assoc _ _ _
    rw [ha, xorSum_swap]
    apply xorSum_congr
    intro r
    exact xorSum_and_left n (M r' r) (fun i => (C.outputs r).oIn i && x i)
  have h2 : xorSum k (fun j => xorSum m (fun r => M r' r && (C.outputs r).oGate j) && evalGates C x j) =
      xorSum m (fun r => M r' r && xorSum k (fun j => (C.outputs r).oGate j && evalGates C x j)) := by
    have hb : xorSum k (fun j => xorSum m (fun r => M r' r && (C.outputs r).oGate j) && evalGates C x j) =
        xorSum k (fun j => xorSum m (fun r => M r' r && ((C.outputs r).oGate j && evalGates C x j))) := by
      apply xorSum_congr
      intro j
      rw [← xorSum_and_right]
      apply xorSum_congr
      intro r
      exact bool_and_assoc _ _ _
    rw [hb, xorSum_swap]
    apply xorSum_congr
    intro r
    exact xorSum_and_left k (M r' r) (fun j => (C.outputs r).oGate j && evalGates C x j)
  rw [h1, h2, ← xorSum_xor, ← xorSum_xor]
  apply xorSum_congr
  intro r
  rw [← hC x r]
  unfold evalCircuit
  dsimp only
  rw [← bool_and_xor_left, ← bool_and_xor_left]

/-- Pull back a constant + linear form along an `AffineMap`. -/
def pullbackConst {n' n : Nat} (T : AffineMap n' n) (c : Bool) (a : Fin n → Bool) : Bool :=
  xor c (xorSum n (fun i => a i && T.c i))

def pullbackLin {n' n : Nat} (T : AffineMap n' n) (a : Fin n → Bool) : Fin n' → Bool :=
  fun t => xorSum n (fun i => a i && T.M i t)

theorem pullback_affine_eq {n' n : Nat} (T : AffineMap n' n)
    (c : Bool) (a : Fin n → Bool) (y : BitString n') :
    xor c (xorSum n (fun i => a i && evalAffine T y i)) =
    xor (pullbackConst T c a) (xorSum n' (fun t => pullbackLin T a t && y t)) := by
  unfold pullbackConst pullbackLin evalAffine
  have h1 : xorSum n (fun i => a i && xor (T.c i) (xorSum n' (fun t => T.M i t && y t))) =
      xor (xorSum n (fun i => a i && T.c i))
          (xorSum n (fun i => a i && xorSum n' (fun t => T.M i t && y t))) := by
    rw [← xorSum_xor]
    apply xorSum_congr
    intro i
    exact bool_and_xor_left _ _ _
  have h2 : xorSum n (fun i => a i && xorSum n' (fun t => T.M i t && y t)) =
      xorSum n' (fun t => xorSum n (fun i => a i && T.M i t) && y t) := by
    have ha : xorSum n (fun i => a i && xorSum n' (fun t => T.M i t && y t)) =
        xorSum n (fun i => xorSum n' (fun t => (a i && T.M i t) && y t)) := by
      apply xorSum_congr
      intro i
      rw [← xorSum_and_left]
      apply xorSum_congr
      intro t
      exact (bool_and_assoc _ _ _).symm
    rw [ha, xorSum_swap]
    apply xorSum_congr
    intro t
    exact xorSum_and_right n (fun i => a i && T.M i t) (y t)
  rw [h1, h2, bool_xor_assoc]

/-- Pull back an entire circuit `C` along an `AffineMap T`. -/
def pullbackCircuit {n' n m k : Nat} (T : AffineMap n' n) (C : BoolCircuit n m k) :
    BoolCircuit n' m k where
  gates := fun j =>
    let g := C.gates j
    { lConst := pullbackConst T g.lConst g.lIn
      lIn := pullbackLin T g.lIn
      lPrev := g.lPrev
      rConst := pullbackConst T g.rConst g.rIn
      rIn := pullbackLin T g.rIn
      rPrev := g.rPrev }
  outputs := fun r =>
    let o := C.outputs r
    { oConst := pullbackConst T o.oConst o.oIn
      oIn := pullbackLin T o.oIn
      oGate := o.oGate }

theorem evalGates_pullbackCircuit {n' n m k : Nat} (T : AffineMap n' n)
    (C : BoolCircuit n m k) (y : BitString n') :
    ∀ j : Fin k, evalGates (pullbackCircuit T C) y j = evalGates C (evalAffine T y) j := by
  intro ⟨j, hj⟩
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rw [evalGates_eq (pullbackCircuit T C) y ⟨j, hj⟩, evalGates_eq C (evalAffine T y) ⟨j, hj⟩]
    unfold evalGateLhs evalGateRhs
    dsimp only
    have hfields :
        ((pullbackCircuit T C).gates ⟨j, hj⟩).lConst = pullbackConst T (C.gates ⟨j, hj⟩).lConst (C.gates ⟨j, hj⟩).lIn ∧
        ((pullbackCircuit T C).gates ⟨j, hj⟩).lIn = pullbackLin T (C.gates ⟨j, hj⟩).lIn ∧
        ((pullbackCircuit T C).gates ⟨j, hj⟩).lPrev = (C.gates ⟨j, hj⟩).lPrev ∧
        ((pullbackCircuit T C).gates ⟨j, hj⟩).rConst = pullbackConst T (C.gates ⟨j, hj⟩).rConst (C.gates ⟨j, hj⟩).rIn ∧
        ((pullbackCircuit T C).gates ⟨j, hj⟩).rIn = pullbackLin T (C.gates ⟨j, hj⟩).rIn ∧
        ((pullbackCircuit T C).gates ⟨j, hj⟩).rPrev = (C.gates ⟨j, hj⟩).rPrev :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2.1, hfields.2.2.2.2.2]
    have hLprev : xorSum j (fun p => (C.gates ⟨j, hj⟩).lPrev p &&
        evalGates (pullbackCircuit T C) y ⟨p.val, Nat.lt_trans p.isLt hj⟩) =
        xorSum j (fun p => (C.gates ⟨j, hj⟩).lPrev p &&
        evalGates C (evalAffine T y) ⟨p.val, Nat.lt_trans p.isLt hj⟩) := by
      apply xorSum_congr
      intro p
      rw [ih p.val p.isLt (Nat.lt_trans p.isLt hj)]
    have hRprev : xorSum j (fun p => (C.gates ⟨j, hj⟩).rPrev p &&
        evalGates (pullbackCircuit T C) y ⟨p.val, Nat.lt_trans p.isLt hj⟩) =
        xorSum j (fun p => (C.gates ⟨j, hj⟩).rPrev p &&
        evalGates C (evalAffine T y) ⟨p.val, Nat.lt_trans p.isLt hj⟩) := by
      apply xorSum_congr
      intro p
      rw [ih p.val p.isLt (Nat.lt_trans p.isLt hj)]
    rw [hLprev, hRprev]
    have hL := pullback_affine_eq T (C.gates ⟨j, hj⟩).lConst (C.gates ⟨j, hj⟩).lIn y
    have hR := pullback_affine_eq T (C.gates ⟨j, hj⟩).rConst (C.gates ⟨j, hj⟩).rIn y
    rw [← bool_xor_assoc, ← bool_xor_assoc, ← hL]
    rw [← bool_xor_assoc, ← bool_xor_assoc, ← hR]

theorem evalCircuit_pullbackCircuit {n' n m k : Nat} (T : AffineMap n' n)
    (C : BoolCircuit n m k) (y : BitString n') (r : Fin m) :
    evalCircuit (pullbackCircuit T C) y r = evalCircuit C (evalAffine T y) r := by
  unfold evalCircuit
  dsimp only
  have hfields :
      ((pullbackCircuit T C).outputs r).oConst = pullbackConst T (C.outputs r).oConst (C.outputs r).oIn ∧
      ((pullbackCircuit T C).outputs r).oIn = pullbackLin T (C.outputs r).oIn ∧
      ((pullbackCircuit T C).outputs r).oGate = (C.outputs r).oGate :=
    ⟨rfl, rfl, rfl⟩
  rw [hfields.1, hfields.2.1, hfields.2.2]
  have hg : xorSum k (fun j => (C.outputs r).oGate j && evalGates (pullbackCircuit T C) y j) =
      xorSum k (fun j => (C.outputs r).oGate j && evalGates C (evalAffine T y) j) := by
    apply xorSum_congr
    intro j
    rw [evalGates_pullbackCircuit T C y j]
  rw [hg]
  have hO := pullback_affine_eq T (C.outputs r).oConst (C.outputs r).oIn y
  rw [← bool_xor_assoc, ← bool_xor_assoc, ← hO]

/-- Pulling back inputs along any `AffineMap` preserves multiplicative complexity. -/
theorem mc_input_affine_pullback {n' n m k : Nat} (T : AffineMap n' n)
    {F : Fin m → BitString n → Bool} (hMC : HasMC F k) :
    HasMC (fun r y => F r (evalAffine T y)) k := by
  obtain ⟨C, hC⟩ := hMC
  refine ⟨pullbackCircuit T C, fun y r => ?_⟩
  rw [evalCircuit_pullbackCircuit T C y r, hC (evalAffine T y) r]

/-- If gate `0` of a `(k + 1)`-gate circuit computes an affine function, gate `0` can be
    eliminated to obtain an equivalent `k`-gate circuit. -/
theorem elim_gate0_of_affine {n m k : Nat} (C : BoolCircuit n m (k + 1))
    (haff : IsAffine (fun x => evalGates C x ⟨0, Nat.zero_lt_succ k⟩)) :
    ∃ C' : BoolCircuit n m k, ∀ x r, evalCircuit C' x r = evalCircuit C x r := by
  obtain ⟨c0, a0, h0⟩ := haff
  dsimp only at h0
  let C' : BoolCircuit n m k := {
    gates := fun j =>
      let g := C.gates ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      let wL0 := g.lPrev ⟨0, Nat.zero_lt_succ j.val⟩
      let wR0 := g.rPrev ⟨0, Nat.zero_lt_succ j.val⟩
      { lConst := xor g.lConst (wL0 && c0)
        lIn := fun i => xor (g.lIn i) (wL0 && a0 i)
        lPrev := fun p => g.lPrev ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩
        rConst := xor g.rConst (wR0 && c0)
        rIn := fun i => xor (g.rIn i) (wR0 && a0 i)
        rPrev := fun p => g.rPrev ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ }
    outputs := fun r =>
      let o := C.outputs r
      let wO0 := o.oGate ⟨0, Nat.zero_lt_succ k⟩
      { oConst := xor o.oConst (wO0 && c0)
        oIn := fun i => xor (o.oIn i) (wO0 && a0 i)
        oGate := fun j => o.oGate ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ }
  }
  have hwire : ∀ (x : BitString n) (c : Bool) (lin : Fin n → Bool) (w0 : Bool) (rest : Bool),
      xor (xor c (w0 && c0))
          (xor (xorSum n (fun i => xor (lin i) (w0 && a0 i) && x i)) rest) =
      xor c (xor (xorSum n (fun i => lin i && x i))
                 (xor (w0 && evalGates C x ⟨0, Nat.zero_lt_succ k⟩) rest)) := by
    intro x c lin w0 rest
    have hlin : xorSum n (fun i => xor (lin i) (w0 && a0 i) && x i) =
        xor (xorSum n (fun i => lin i && x i))
            (w0 && xorSum n (fun i => a0 i && x i)) := by
      have ha : xorSum n (fun i => xor (lin i) (w0 && a0 i) && x i) =
          xor (xorSum n (fun i => lin i && x i))
              (xorSum n (fun i => (w0 && a0 i) && x i)) := by
        rw [← xorSum_xor]
        apply xorSum_congr
        intro i
        exact bool_and_xor_right _ _ _
      rw [ha]
      congr 1
      rw [← xorSum_and_left]
      apply xorSum_congr
      intro i
      exact bool_and_assoc _ _ _
    rw [hlin, h0 x, bool_and_xor_left]
    generalize xorSum n (fun i => lin i && x i) = L
    generalize (w0 && c0) = P
    generalize (w0 && xorSum n (fun i => a0 i && x i)) = Q
    cases c <;> cases P <;> cases L <;> cases Q <;> cases rest <;> rfl
  have hgates : ∀ (x : BitString n) (j : Nat) (hj : j < k),
      evalGates C' x ⟨j, hj⟩ = evalGates C x ⟨j + 1, Nat.succ_lt_succ hj⟩ := by
    intro x j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      rw [evalGates_eq C' x ⟨j, hj⟩, evalGates_eq C x ⟨j + 1, Nat.succ_lt_succ hj⟩]
      unfold evalGateLhs evalGateRhs
      dsimp only
      have hLprev : xorSum j (fun p => (C'.gates ⟨j, hj⟩).lPrev p &&
          evalGates C' x ⟨p.val, Nat.lt_trans p.isLt hj⟩) =
          xorSum j (fun p => (C.gates ⟨j + 1, Nat.succ_lt_succ hj⟩).lPrev
            ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ &&
            evalGates C x ⟨p.val + 1, Nat.lt_trans (Nat.succ_lt_succ p.isLt) (Nat.succ_lt_succ hj)⟩) := by
        apply xorSum_congr
        intro p
        rw [ih p.val p.isLt (Nat.lt_trans p.isLt hj)]
      have hRprev : xorSum j (fun p => (C'.gates ⟨j, hj⟩).rPrev p &&
          evalGates C' x ⟨p.val, Nat.lt_trans p.isLt hj⟩) =
          xorSum j (fun p => (C.gates ⟨j + 1, Nat.succ_lt_succ hj⟩).rPrev
            ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ &&
            evalGates C x ⟨p.val + 1, Nat.lt_trans (Nat.succ_lt_succ p.isLt) (Nat.succ_lt_succ hj)⟩) := by
        apply xorSum_congr
        intro p
        rw [ih p.val p.isLt (Nat.lt_trans p.isLt hj)]
      rw [hLprev, hRprev]
      rw [xorSum_succ_front j (fun p => (C.gates ⟨j + 1, Nat.succ_lt_succ hj⟩).lPrev p &&
          evalGates C x ⟨p.val, Nat.lt_trans p.isLt (Nat.succ_lt_succ hj)⟩)]
      rw [xorSum_succ_front j (fun p => (C.gates ⟨j + 1, Nat.succ_lt_succ hj⟩).rPrev p &&
          evalGates C x ⟨p.val, Nat.lt_trans p.isLt (Nat.succ_lt_succ hj)⟩)]
      have hLf : (C'.gates ⟨j, hj⟩).lConst = xor (C.gates ⟨j + 1, Nat.succ_lt_succ hj⟩).lConst
            ((C.gates ⟨j + 1, Nat.succ_lt_succ hj⟩).lPrev ⟨0, Nat.zero_lt_succ j⟩ && c0) ∧
          (C'.gates ⟨j, hj⟩).lIn = (fun i => xor ((C.gates ⟨j + 1, Nat.succ_lt_succ hj⟩).lIn i)
            ((C.gates ⟨j + 1, Nat.succ_lt_succ hj⟩).lPrev ⟨0, Nat.zero_lt_succ j⟩ && a0 i)) :=
        ⟨rfl, rfl⟩
      have hRf : (C'.gates ⟨j, hj⟩).rConst = xor (C.gates ⟨j + 1, Nat.succ_lt_succ hj⟩).rConst
            ((C.gates ⟨j + 1, Nat.succ_lt_succ hj⟩).rPrev ⟨0, Nat.zero_lt_succ j⟩ && c0) ∧
          (C'.gates ⟨j, hj⟩).rIn = (fun i => xor ((C.gates ⟨j + 1, Nat.succ_lt_succ hj⟩).rIn i)
            ((C.gates ⟨j + 1, Nat.succ_lt_succ hj⟩).rPrev ⟨0, Nat.zero_lt_succ j⟩ && a0 i)) :=
        ⟨rfl, rfl⟩
      rw [hLf.1, hLf.2, hRf.1, hRf.2, hwire, hwire]
  refine ⟨C', fun x r => ?_⟩
  unfold evalCircuit
  dsimp only
  have hOprev : xorSum k (fun j => (C'.outputs r).oGate j && evalGates C' x j) =
      xorSum k (fun j => (C.outputs r).oGate ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ &&
      evalGates C x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
    apply xorSum_congr
    intro j
    rw [hgates x j.val j.isLt]
  rw [hOprev]
  rw [xorSum_succ_front k (fun j => (C.outputs r).oGate j && evalGates C x j)]
  have hOf : (C'.outputs r).oConst = xor (C.outputs r).oConst ((C.outputs r).oGate ⟨0, Nat.zero_lt_succ k⟩ && c0) ∧
      (C'.outputs r).oIn = (fun i => xor ((C.outputs r).oIn i) ((C.outputs r).oGate ⟨0, Nat.zero_lt_succ k⟩ && a0 i)) :=
    ⟨rfl, rfl⟩
  rw [hOf.1, hOf.2, hwire]

/-- Gate-0 evaluation formula in terms of its constant and input masks only. -/
theorem evalGates_zero {n m k : Nat} (C : BoolCircuit n m (k + 1)) (x : BitString n) :
    let g0 := C.gates ⟨0, Nat.zero_lt_succ k⟩
    evalGates C x ⟨0, Nat.zero_lt_succ k⟩ =
      (xor g0.lConst (xorSum n (fun i => g0.lIn i && x i)) &&
       xor g0.rConst (xorSum n (fun i => g0.rIn i && x i))) := by
  rw [evalGates_eq C x ⟨0, Nat.zero_lt_succ k⟩]
  unfold evalGateLhs evalGateRhs
  simp only [xorSum, bool_xor_false]

/-- First-gate hyperplane elimination (`mc_first_gate_hyperplane_elim`):
    Given `HasMC F (k + 1)`, either `HasMC F k`, or there exist two distinct nonzero linear masks
    `u, v : Fin n → Bool` such that restricting inputs to ANY affine subspace where any of
    `u · x`, `v · x`, or `(u ⊕ v) · x` is constant reduces multiplicative complexity to `≤ k`. -/
theorem mc_first_gate_hyperplane_elim {n m k : Nat} {F : Fin m → BitString n → Bool}
    (hMC : HasMC F (k + 1)) :
    HasMC F k ∨
      ∃ u v : Fin n → Bool,
        u ≠ (fun _ => false) ∧ v ≠ (fun _ => false) ∧ u ≠ v ∧
        ∀ (n' : Nat) (T : AffineMap n' n) (b : Bool),
          ((∀ y : BitString n', xorSum n (fun i => u i && evalAffine T y i) = b) ∨
           (∀ y : BitString n', xorSum n (fun i => v i && evalAffine T y i) = b) ∨
           (∀ y : BitString n', xorSum n (fun i => xor (u i) (v i) && evalAffine T y i) = b)) →
          HasMC (fun r y => F r (evalAffine T y)) k := by
  obtain ⟨C, hC⟩ := hMC
  let g0 := C.gates ⟨0, Nat.zero_lt_succ k⟩
  let u := g0.lIn
  let v := g0.rIn
  by_cases hu : u = (fun _ => false)
  · left
    have haff : IsAffine (fun x => evalGates C x ⟨0, Nat.zero_lt_succ k⟩) := by
      refine ⟨g0.lConst && g0.rConst, fun i => g0.lConst && v i, fun x => ?_⟩
      dsimp only
      rw [evalGates_zero]
      have hu0 : xorSum n (fun i => u i && x i) = false := by
        refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
        intro i
        rw [hu]
        rfl
      change (xor g0.lConst (xorSum n (fun i => u i && x i)) &&
              xor g0.rConst (xorSum n (fun i => v i && x i))) = _
      rw [hu0, bool_xor_false, bool_and_xor_left, xorSum_scale_left]
    obtain ⟨C', hC'⟩ := elim_gate0_of_affine C haff
    exact ⟨C', fun x r => (hC' x r).trans (hC x r)⟩
  · by_cases hv : v = (fun _ => false)
    · left
      have haff : IsAffine (fun x => evalGates C x ⟨0, Nat.zero_lt_succ k⟩) := by
        refine ⟨g0.lConst && g0.rConst, fun i => u i && g0.rConst, fun x => ?_⟩
        dsimp only
        rw [evalGates_zero]
        have hv0 : xorSum n (fun i => v i && x i) = false := by
          refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
          intro i
          rw [hv]
          rfl
        change (xor g0.lConst (xorSum n (fun i => u i && x i)) &&
                xor g0.rConst (xorSum n (fun i => v i && x i))) = _
        rw [hv0, bool_xor_false, bool_and_xor_right, xorSum_scale_right]
      obtain ⟨C', hC'⟩ := elim_gate0_of_affine C haff
      exact ⟨C', fun x r => (hC' x r).trans (hC x r)⟩
    · by_cases huv : u = v
      · left
        have haff : IsAffine (fun x => evalGates C x ⟨0, Nat.zero_lt_succ k⟩) := by
          let d := decide (g0.lConst = g0.rConst)
          refine ⟨g0.lConst && g0.rConst, fun i => d && u i, fun x => ?_⟩
          dsimp only
          rw [evalGates_zero]
          change (xor g0.lConst (xorSum n (fun i => u i && x i)) &&
                  xor g0.rConst (xorSum n (fun i => v i && x i))) = _
          rw [← huv, bool_and_xor_same, xorSum_scale_left]
        obtain ⟨C', hC'⟩ := elim_gate0_of_affine C haff
        exact ⟨C', fun x r => (hC' x r).trans (hC x r)⟩
      · right
        refine ⟨u, v, hu, hv, huv, ?_⟩
        intro n' T b hcase
        let CT := pullbackCircuit T C
        have hCT : Computes CT (fun r y => F r (evalAffine T y)) := by
          intro y r
          rw [evalCircuit_pullbackCircuit T C y r, hC (evalAffine T y) r]
        have hgate0 : ∀ y : BitString n',
            evalGates CT y ⟨0, Nat.zero_lt_succ k⟩ =
              (xor g0.lConst (xorSum n (fun i => u i && evalAffine T y i)) &&
               xor g0.rConst (xorSum n (fun i => v i && evalAffine T y i))) := by
          intro y
          rw [evalGates_pullbackCircuit T C y ⟨0, Nat.zero_lt_succ k⟩, evalGates_zero]
        have haff : IsAffine (fun y => evalGates CT y ⟨0, Nat.zero_lt_succ k⟩) := by
          rcases hcase with hconst_u | hconst_v | hconst_uv
          · let s := xor g0.lConst b
            refine ⟨s && pullbackConst T g0.rConst v, fun t => s && pullbackLin T v t, fun y => ?_⟩
            dsimp only
            rw [hgate0 y, hconst_u y, pullback_affine_eq T g0.rConst v y,
                bool_and_xor_left, xorSum_scale_left]
          · let s := xor g0.rConst b
            refine ⟨pullbackConst T g0.lConst u && s, fun t => pullbackLin T u t && s, fun y => ?_⟩
            dsimp only
            rw [hgate0 y, hconst_v y, pullback_affine_eq T g0.lConst u y,
                bool_and_xor_right, xorSum_scale_right]
          · have hv_eq : ∀ y, xorSum n (fun i => v i && evalAffine T y i) =
                xor b (xorSum n (fun i => u i && evalAffine T y i)) := by
              intro y
              have hxy : xor (xorSum n (fun i => u i && evalAffine T y i))
                             (xorSum n (fun i => v i && evalAffine T y i)) = b := by
                rw [← xorSum_xor]
                refine Eq.trans (xorSum_congr ?_) (hconst_uv y)
                intro i
                exact (bool_and_xor_right _ _ _).symm
              have h := congrArg (fun z => xor z (xorSum n (fun i => u i && evalAffine T y i))) hxy
              dsimp only at h
              rw [bool_xor_comm _ (xorSum n _), bool_xor_cancel_left] at h
              rw [h, bool_xor_comm]
            let c1 := pullbackConst T g0.lConst u
            let c2 := pullbackConst T (xor g0.rConst b) u
            let d := decide (c1 = c2)
            refine ⟨c1 && c2, fun t => d && pullbackLin T u t, fun y => ?_⟩
            dsimp only
            rw [hgate0 y, hv_eq y, ← bool_xor_assoc]
            rw [pullback_affine_eq T g0.lConst u y,
                pullback_affine_eq T (xor g0.rConst b) u y]
            rw [bool_and_xor_same, xorSum_scale_left]
        obtain ⟨C', hC'⟩ := elim_gate0_of_affine CT haff
        exact ⟨C', fun y r => (hC' y r).trans (hCT y r)⟩

/-- Helper wire transformation for `mc_nonlinear_var_elim`: eliminates coordinate `v`
    (substituting `x v := wConst ⊕ (wIn' · x) ⊕ (wPrev · prev_{< j0})`) and deletes gate `j0`. -/
theorem subst_wire_eval {n k q : Nat} (v : Fin n) (j0 : Fin (k + 1)) (hq : j0.val ≤ q)
    (wConst : Bool) (wIn' : Fin n → Bool) (wPrev : Fin j0.val → Bool)
    (c : Bool) (lin : Fin n → Bool) (prev : Fin (q + 1) → Bool)
    (x : BitString n)
    (gOld : Fin (q + 1) → Bool) (gNew : Fin q → Bool)
    (hg0 : gOld ⟨j0.val, by omega⟩ = false)
    (hg_agree : ∀ p : Fin q,
      gNew p = gOld ⟨(skipIdx (k := q) ⟨j0.val, by omega⟩ p).val,
                     (skipIdx (k := q) ⟨j0.val, by omega⟩ p).isLt⟩) :
    let ψ : Bool :=
      xor wConst (xor (xorSum n (fun i => wIn' i && x i))
                      (xorSum j0.val (fun p => wPrev p && gOld ⟨p.val, by omega⟩)))
    let c' : Bool := xor c (lin v && wConst)
    let lin' : Fin n → Bool := fun i => xor (if i = v then false else lin i) (lin v && wIn' i)
    let prev' : Fin q → Bool := fun p =>
      if hp : p.val < j0.val then
        xor (prev ⟨p.val, by omega⟩) (lin v && wPrev ⟨p.val, hp⟩)
      else
        prev ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩
    xor c' (xor (xorSum n (fun i => lin' i && x i)) (xorSum q (fun p => prev' p && gNew p))) =
    xor c (xor (xorSum n (fun i => lin i && setCoord x v ψ i))
               (xorSum (q + 1) (fun p => prev p && gOld p))) := by
  intro ψ c' lin' prev'
  have hlin_new : xorSum n (fun i => lin' i && x i) =
      xor (xorSum n (fun i => (if i = v then false else lin i) && x i))
          (lin v && xorSum n (fun i => wIn' i && x i)) := by
    have h1 : xorSum n (fun i => lin' i && x i) =
        xor (xorSum n (fun i => (if i = v then false else lin i) && x i))
            (xorSum n (fun i => (lin v && wIn' i) && x i)) := by
      rw [← xorSum_xor]
      apply xorSum_congr
      intro i
      exact bool_and_xor_right _ _ _
    rw [h1]
    congr 1
    rw [← xorSum_and_left]
    apply xorSum_congr
    intro i
    exact bool_and_assoc _ _ _
  have hlin_old : xorSum n (fun i => lin i && setCoord x v ψ i) =
      xor (lin v && ψ)
          (xorSum n (fun i => (if i = v then false else lin i) && x i)) := by
    rw [xorSum_split_at v (fun i => lin i && setCoord x v ψ i)]
    rw [setCoord_self]
    congr 1
    apply xorSum_congr
    intro i
    by_cases hi : i = v
    · simp [hi]
    · simp [hi, setCoord_ne x v i ψ hi]
  have hprev_new : xorSum q (fun p => prev' p && gNew p) =
      xor (xorSum (q + 1) (fun p => prev p && gOld p))
          (lin v && xorSum j0.val (fun p => wPrev p && gOld ⟨p.val, by omega⟩)) := by
    let j0q : Fin (q + 1) := ⟨j0.val, by omega⟩
    have hskip : xorSum (q + 1) (fun p => prev p && gOld p) =
        xorSum q (fun p => prev (skipIdx j0q p) && gOld (skipIdx j0q p)) := by
      apply xorSum_skip_false j0q (fun p => prev p && gOld p)
      show (prev j0q && gOld j0q) = false
      rw [hg0, bool_and_false]
    rw [hskip]
    have hdiff : xorSum q (fun p => prev' p && gNew p) =
        xor (xorSum q (fun p => prev (skipIdx j0q p) && gOld (skipIdx j0q p)))
            (xorSum q (fun p =>
              if hp : p.val < j0.val then
                (lin v && wPrev ⟨p.val, hp⟩) && gOld ⟨p.val, by omega⟩
              else false)) := by
      rw [← xorSum_xor]
      apply xorSum_congr
      intro p
      rw [hg_agree p]
      dsimp only [prev', skipIdx, j0q]
      by_cases hp : p.val < j0.val
      · simp only [hp, ↓reduceDIte, ↓reduceIte]
        exact bool_and_xor_right _ _ _
      · simp only [hp, ↓reduceDIte, ↓reduceIte, bool_xor_false]
    rw [hdiff]
    congr 1
    rw [xorSum_eq_prefix hq]
    · rw [← xorSum_and_left]
      apply xorSum_congr
      intro p
      simp only [p.isLt, ↓reduceDIte]
      exact bool_and_assoc _ _ _
    · intro p hge
      have hnot : ¬ (p.val < j0.val) := by omega
      simp [hnot]
  rw [hlin_new, hlin_old, hprev_new]
  dsimp only [c', ψ]
  rw [bool_and_xor_left, bool_and_xor_left]
  generalize (lin v && wConst) = A
  generalize xorSum n (fun i => (if i = v then false else lin i) && x i) = B
  generalize (lin v && xorSum n (fun i => wIn' i && x i)) = D
  generalize xorSum (q + 1) (fun p => prev p && gOld p) = E
  generalize (lin v && xorSum j0.val (fun p => wPrev p && gOld ⟨p.val, by omega⟩)) = G
  cases c <;> cases A <;> cases B <;> cases D <;> cases E <;> cases G <;> rfl

/-- Nonlinear variable gate-elimination (`mc_nonlinear_var_elim`):
    If `HasMC F (k + 1)` and some output of `F` has non-constant partial derivative with respect
    to coordinate `v`, then there exists a substitution `ψ : BitString n → Bool` independent of
    `v` such that substituting `x_v := ψ(x)` reduces multiplicative complexity to `≤ k`. -/
theorem mc_nonlinear_var_elim {n m k : Nat} {F : Fin m → BitString n → Bool}
    (v : Fin n) (hMC : HasMC F (k + 1))
    (hnonlin : ∃ (r : Fin m) (x y : BitString n),
      xor (F r (setCoord x v true)) (F r (setCoord x v false)) ≠
      xor (F r (setCoord y v true)) (F r (setCoord y v false))) :
    ∃ ψ : BitString n → Bool,
      (∀ x b, ψ (setCoord x v b) = ψ x) ∧
      HasMC (fun r x => F r (setCoord x v (ψ x))) k := by
  obtain ⟨C, hC⟩ := hMC
  let usesV : Fin (k + 1) → Bool := fun j => (C.gates j).lIn v || (C.gates j).rIn v
  have hindep_prefix : ∀ (limit : Nat) (_hlim : limit ≤ k + 1),
      (∀ j : Fin (k + 1), j.val < limit → usesV j = false) →
      ∀ (j : Fin (k + 1)), j.val < limit →
        ∀ x b, evalGates C (setCoord x v b) j = evalGates C x j := by
    intro limit _hlim hno ⟨j, hj⟩
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hjlim x b
      rw [evalGates_eq C (setCoord x v b) ⟨j, hj⟩, evalGates_eq C x ⟨j, hj⟩]
      unfold evalGateLhs evalGateRhs
      dsimp only
      have huse := hno ⟨j, hj⟩ hjlim
      dsimp only [usesV] at huse
      have hl : (C.gates ⟨j, hj⟩).lIn v = false := by
        cases h1 : (C.gates ⟨j, hj⟩).lIn v
        · rfl
        · rw [h1] at huse; cases huse
      have hr : (C.gates ⟨j, hj⟩).rIn v = false := by
        cases h2 : (C.gates ⟨j, hj⟩).rIn v
        · rfl
        · rw [h2, hl] at huse; cases huse
      have hLin : xorSum n (fun i => (C.gates ⟨j, hj⟩).lIn i && setCoord x v b i) =
          xorSum n (fun i => (C.gates ⟨j, hj⟩).lIn i && x i) := by
        apply xorSum_congr
        intro i
        by_cases hi : i = v
        · subst hi; simp [hl]
        · simp [setCoord_ne x v i b hi]
      have hRin : xorSum n (fun i => (C.gates ⟨j, hj⟩).rIn i && setCoord x v b i) =
          xorSum n (fun i => (C.gates ⟨j, hj⟩).rIn i && x i) := by
        apply xorSum_congr
        intro i
        by_cases hi : i = v
        · subst hi; simp [hr]
        · simp [setCoord_ne x v i b hi]
      have hLprev : xorSum j (fun p => (C.gates ⟨j, hj⟩).lPrev p &&
          evalGates C (setCoord x v b) ⟨p.val, Nat.lt_trans p.isLt hj⟩) =
          xorSum j (fun p => (C.gates ⟨j, hj⟩).lPrev p &&
          evalGates C x ⟨p.val, Nat.lt_trans p.isLt hj⟩) := by
        apply xorSum_congr
        intro p
        rw [ih p.val p.isLt (Nat.lt_trans p.isLt hj) (Nat.lt_trans p.isLt hjlim) x b]
      have hRprev : xorSum j (fun p => (C.gates ⟨j, hj⟩).rPrev p &&
          evalGates C (setCoord x v b) ⟨p.val, Nat.lt_trans p.isLt hj⟩) =
          xorSum j (fun p => (C.gates ⟨j, hj⟩).rPrev p &&
          evalGates C x ⟨p.val, Nat.lt_trans p.isLt hj⟩) := by
        apply xorSum_congr
        intro p
        rw [ih p.val p.isLt (Nat.lt_trans p.isLt hj) (Nat.lt_trans p.isLt hjlim) x b]
      rw [hLin, hRin, hLprev, hRprev]
  cases hfind : findMinFin (k + 1) usesV with
  | none =>
    exfalso
    have hnone := findMinFin_none hfind
    have hall_indep : ∀ j : Fin (k + 1), ∀ x b,
        evalGates C (setCoord x v b) j = evalGates C x j :=
      fun j => hindep_prefix (k + 1) (Nat.le_refl _) (fun q _ => hnone q) j j.isLt
    obtain ⟨r, x, y, hdiff⟩ := hnonlin
    have hderiv : ∀ z : BitString n,
        xor (F r (setCoord z v true)) (F r (setCoord z v false)) = (C.outputs r).oIn v := by
      intro z
      rw [← hC (setCoord z v true) r, ← hC (setCoord z v false) r]
      unfold evalCircuit
      dsimp only
      have hgt : xorSum (k + 1) (fun j => (C.outputs r).oGate j && evalGates C (setCoord z v true) j) =
          xorSum (k + 1) (fun j => (C.outputs r).oGate j && evalGates C z j) := by
        apply xorSum_congr; intro j; rw [hall_indep j z true]
      have hgf : xorSum (k + 1) (fun j => (C.outputs r).oGate j && evalGates C (setCoord z v false) j) =
          xorSum (k + 1) (fun j => (C.outputs r).oGate j && evalGates C z j) := by
        apply xorSum_congr; intro j; rw [hall_indep j z false]
      rw [hgt, hgf]
      rw [xorSum_split_at v (fun i => (C.outputs r).oIn i && setCoord z v true i)]
      rw [xorSum_split_at v (fun i => (C.outputs r).oIn i && setCoord z v false i)]
      rw [setCoord_self, setCoord_self, bool_and_true, bool_and_false, bool_false_xor]
      have hrest : xorSum n (fun i => if i = v then false else (C.outputs r).oIn i && setCoord z v true i) =
          xorSum n (fun i => if i = v then false else (C.outputs r).oIn i && setCoord z v false i) := by
        apply xorSum_congr
        intro i
        by_cases hi : i = v
        · simp [hi]
        · simp [hi, setCoord_ne z v i true hi, setCoord_ne z v i false hi]
      rw [hrest]
      generalize (C.outputs r).oConst = oc
      generalize (C.outputs r).oIn v = ov
      generalize xorSum n (fun i => if i = v then false else (C.outputs r).oIn i && setCoord z v false i) = ol
      generalize xorSum (k + 1) (fun j => (C.outputs r).oGate j && evalGates C z j) = og
      cases oc <;> cases ov <;> cases ol <;> cases og <;> rfl
    rw [hderiv x, hderiv y] at hdiff
    exact hdiff rfl
  | some j0 =>
    obtain ⟨hj0_uses, hj0_min⟩ := findMinFin_some hfind
    have hprev_indep : ∀ (j : Fin (k + 1)), j.val < j0.val →
        ∀ x b, evalGates C (setCoord x v b) j = evalGates C x j :=
      hindep_prefix j0.val (Nat.le_of_lt j0.isLt) hj0_min
    let g0 := C.gates j0
    let pickLeft : Bool := g0.lIn v
    let wConst : Bool := if pickLeft then g0.lConst else g0.rConst
    let wIn : Fin n → Bool := if pickLeft then g0.lIn else g0.rIn
    let wPrev : Fin j0.val → Bool := if pickLeft then g0.lPrev else g0.rPrev
    have hwInv : wIn v = true := by
      dsimp only [wIn, pickLeft, g0]
      cases hl : (C.gates j0).lIn v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [usesV] at hj0_uses
        rw [hl] at hj0_uses
        exact hj0_uses
      · simp [hl]
    let wIn' : Fin n → Bool := fun i => if i = v then false else wIn i
    have hwIn'v : wIn' v = false := by simp [wIn']
    let ψ : BitString n → Bool := fun x =>
      xor wConst
        (xor (xorSum n (fun i => wIn' i && x i))
             (xorSum j0.val (fun p => wPrev p && evalGates C x ⟨p.val, Nat.lt_trans p.isLt j0.isLt⟩)))
    have hψ_indep : ∀ x b, ψ (setCoord x v b) = ψ x := by
      intro x b
      dsimp only [ψ]
      have h1 : xorSum n (fun i => wIn' i && setCoord x v b i) =
          xorSum n (fun i => wIn' i && x i) := by
        apply xorSum_congr
        intro i
        by_cases hi : i = v
        · subst hi; simp [hwIn'v]
        · simp [setCoord_ne x v i b hi]
      have h2 : xorSum j0.val (fun p => wPrev p &&
          evalGates C (setCoord x v b) ⟨p.val, Nat.lt_trans p.isLt j0.isLt⟩) =
          xorSum j0.val (fun p => wPrev p &&
          evalGates C x ⟨p.val, Nat.lt_trans p.isLt j0.isLt⟩) := by
        apply xorSum_congr
        intro p
        rw [hprev_indep ⟨p.val, Nat.lt_trans p.isLt j0.isLt⟩ p.isLt x b]
      rw [h1, h2]
    have hj0_false : ∀ x : BitString n, evalGates C (setCoord x v (ψ x)) j0 = false := by
      intro x
      rw [evalGates_eq C (setCoord x v (ψ x)) j0]
      have hchosen :
          xor wConst (xor (xorSum n (fun i => wIn i && setCoord x v (ψ x) i))
                          (xorSum j0.val (fun p => wPrev p &&
                            evalGates C (setCoord x v (ψ x)) ⟨p.val, Nat.lt_trans p.isLt j0.isLt⟩))) =
          false := by
        rw [xorSum_split_at v (fun i => wIn i && setCoord x v (ψ x) i)]
        rw [hwInv, setCoord_self, bool_true_and]
        have h1 : xorSum n (fun i => if i = v then false else wIn i && setCoord x v (ψ x) i) =
            xorSum n (fun i => wIn' i && x i) := by
          apply xorSum_congr
          intro i
          by_cases hi : i = v
          · subst hi; simp [wIn']
          · simp [hi, wIn', setCoord_ne x v i (ψ x) hi]
        have h2 : xorSum j0.val (fun p => wPrev p &&
            evalGates C (setCoord x v (ψ x)) ⟨p.val, Nat.lt_trans p.isLt j0.isLt⟩) =
            xorSum j0.val (fun p => wPrev p &&
            evalGates C x ⟨p.val, Nat.lt_trans p.isLt j0.isLt⟩) := by
          apply xorSum_congr
          intro p
          rw [hprev_indep ⟨p.val, Nat.lt_trans p.isLt j0.isLt⟩ p.isLt x (ψ x)]
        rw [h1, h2]
        dsimp only [ψ]
        generalize xorSum n (fun i => wIn' i && x i) = A
        generalize xorSum j0.val (fun p => wPrev p &&
            evalGates C x ⟨p.val, Nat.lt_trans p.isLt j0.isLt⟩) = B
        cases wConst <;> cases A <;> cases B <;> rfl
      cases hl : g0.lIn v
      · have hr_zero : evalGateRhs C (setCoord x v (ψ x)) j0 = false := by
          unfold evalGateRhs
          dsimp only [wConst, wIn, wPrev, pickLeft, g0] at hchosen
          rw [hl] at hchosen
          exact hchosen
        rw [hr_zero, bool_and_false]
      · have hl_zero : evalGateLhs C (setCoord x v (ψ x)) j0 = false := by
          unfold evalGateLhs
          dsimp only [wConst, wIn, wPrev, pickLeft, g0] at hchosen
          rw [hl] at hchosen
          exact hchosen
        rw [hl_zero, bool_false_and]
    let C' : BoolCircuit n m k := {
      gates := fun q =>
        if q.val < j0.val then
          C.gates ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
        else
          let g := C.gates ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩
          { lConst := xor g.lConst (g.lIn v && wConst)
            lIn := fun i => xor (if i = v then false else g.lIn i) (g.lIn v && wIn' i)
            lPrev := fun p =>
              if hp : p.val < j0.val then
                xor (g.lPrev ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (g.lIn v && wPrev ⟨p.val, hp⟩)
              else
                g.lPrev ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩
            rConst := xor g.rConst (g.rIn v && wConst)
            rIn := fun i => xor (if i = v then false else g.rIn i) (g.rIn v && wIn' i)
            rPrev := fun p =>
              if hp : p.val < j0.val then
                xor (g.rPrev ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (g.rIn v && wPrev ⟨p.val, hp⟩)
              else
                g.rPrev ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ }
      outputs := fun r =>
        let o := C.outputs r
        { oConst := xor o.oConst (o.oIn v && wConst)
          oIn := fun i => xor (if i = v then false else o.oIn i) (o.oIn v && wIn' i)
          oGate := fun p =>
            if hp : p.val < j0.val then
              xor (o.oGate ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (o.oIn v && wPrev ⟨p.val, hp⟩)
            else
              o.oGate ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ }
    }
    have hgates : ∀ (x : BitString n) (q : Nat) (hq : q < k),
        evalGates C' x ⟨q, hq⟩ = evalGates C (setCoord x v (ψ x)) (skipIdx j0 ⟨q, hq⟩) := by
      intro x q
      induction q using Nat.strongRecOn with
      | ind q ih =>
        intro hq
        by_cases hlt : q < j0.val
        · have hskip : skipIdx j0 ⟨q, hq⟩ = ⟨q, Nat.lt_succ_of_lt hq⟩ := by
            apply Fin.ext; unfold skipIdx; simp [hlt]
          rw [hskip, hprev_indep ⟨q, Nat.lt_succ_of_lt hq⟩ hlt x (ψ x)]
          rw [evalGates_eq C' x ⟨q, hq⟩, evalGates_eq C x ⟨q, Nat.lt_succ_of_lt hq⟩]
          unfold evalGateLhs evalGateRhs
          dsimp only
          have hgate_eq : C'.gates ⟨q, hq⟩ = C.gates ⟨q, Nat.lt_succ_of_lt hq⟩ := by
            dsimp only [C']; simp [hlt]
          rw [hgate_eq]
          have hLprev : xorSum q (fun p => (C.gates ⟨q, Nat.lt_succ_of_lt hq⟩).lPrev p &&
              evalGates C' x ⟨p.val, Nat.lt_trans p.isLt hq⟩) =
              xorSum q (fun p => (C.gates ⟨q, Nat.lt_succ_of_lt hq⟩).lPrev p &&
              evalGates C x ⟨p.val, Nat.lt_trans p.isLt (Nat.lt_succ_of_lt hq)⟩) := by
            apply xorSum_congr
            intro p
            rw [ih p.val p.isLt (Nat.lt_trans p.isLt hq)]
            have hpskip : skipIdx j0 ⟨p.val, Nat.lt_trans p.isLt hq⟩ =
                ⟨p.val, Nat.lt_trans p.isLt (Nat.lt_succ_of_lt hq)⟩ := by
              apply Fin.ext; unfold skipIdx
              have hplt : p.val < j0.val := Nat.lt_trans p.isLt hlt
              simp [hplt]
            rw [hpskip, hprev_indep _ (Nat.lt_trans p.isLt hlt) x (ψ x)]
          have hRprev : xorSum q (fun p => (C.gates ⟨q, Nat.lt_succ_of_lt hq⟩).rPrev p &&
              evalGates C' x ⟨p.val, Nat.lt_trans p.isLt hq⟩) =
              xorSum q (fun p => (C.gates ⟨q, Nat.lt_succ_of_lt hq⟩).rPrev p &&
              evalGates C x ⟨p.val, Nat.lt_trans p.isLt (Nat.lt_succ_of_lt hq)⟩) := by
            apply xorSum_congr
            intro p
            rw [ih p.val p.isLt (Nat.lt_trans p.isLt hq)]
            have hpskip : skipIdx j0 ⟨p.val, Nat.lt_trans p.isLt hq⟩ =
                ⟨p.val, Nat.lt_trans p.isLt (Nat.lt_succ_of_lt hq)⟩ := by
              apply Fin.ext; unfold skipIdx
              have hplt : p.val < j0.val := Nat.lt_trans p.isLt hlt
              simp [hplt]
            rw [hpskip, hprev_indep _ (Nat.lt_trans p.isLt hlt) x (ψ x)]
          rw [hLprev, hRprev]
        · have hge : j0.val ≤ q := by omega
          have hskip : skipIdx j0 ⟨q, hq⟩ = ⟨q + 1, Nat.succ_lt_succ hq⟩ := by
            apply Fin.ext; unfold skipIdx; simp [hlt]
          rw [hskip]
          rw [evalGates_eq C' x ⟨q, hq⟩, evalGates_eq C (setCoord x v (ψ x)) ⟨q + 1, Nat.succ_lt_succ hq⟩]
          unfold evalGateLhs evalGateRhs
          dsimp only
          let gOld : Fin (q + 1) → Bool := fun p =>
            evalGates C (setCoord x v (ψ x)) ⟨p.val, Nat.lt_trans p.isLt (Nat.succ_lt_succ hq)⟩
          let gNew : Fin q → Bool := fun p => evalGates C' x ⟨p.val, Nat.lt_trans p.isLt hq⟩
          have hg0 : gOld ⟨j0.val, by omega⟩ = false := by
            dsimp only [gOld]
            have hfe : (⟨j0.val, Nat.lt_trans (show j0.val < q + 1 by omega) (Nat.succ_lt_succ hq)⟩ : Fin (k + 1)) = j0 :=
              Fin.ext rfl
            rw [hfe]
            exact hj0_false x
          have hg_agree : ∀ p : Fin q,
              gNew p = gOld ⟨(skipIdx (k := q) ⟨j0.val, by omega⟩ p).val,
                             (skipIdx (k := q) ⟨j0.val, by omega⟩ p).isLt⟩ := by
            intro p
            dsimp only [gNew, gOld]
            rw [ih p.val p.isLt (Nat.lt_trans p.isLt hq)]
            congr 1
            apply Fin.ext
            unfold skipIdx
            by_cases hp : p.val < j0.val <;> simp [hp]
          have hψ_eq : xor wConst (xor (xorSum n (fun i => wIn' i && x i))
              (xorSum j0.val (fun p => wPrev p && gOld ⟨p.val, by omega⟩))) = ψ x := by
            dsimp only [ψ, gOld]
            congr 2
            apply xorSum_congr
            intro p
            rw [hprev_indep ⟨p.val, Nat.lt_trans p.isLt j0.isLt⟩ p.isLt x (ψ x)]
          have hL := subst_wire_eval v j0 hge wConst wIn' wPrev
            (C.gates ⟨q + 1, Nat.succ_lt_succ hq⟩).lConst
            (C.gates ⟨q + 1, Nat.succ_lt_succ hq⟩).lIn
            (C.gates ⟨q + 1, Nat.succ_lt_succ hq⟩).lPrev
            x gOld gNew hg0 hg_agree
          have hR := subst_wire_eval v j0 hge wConst wIn' wPrev
            (C.gates ⟨q + 1, Nat.succ_lt_succ hq⟩).rConst
            (C.gates ⟨q + 1, Nat.succ_lt_succ hq⟩).rIn
            (C.gates ⟨q + 1, Nat.succ_lt_succ hq⟩).rPrev
            x gOld gNew hg0 hg_agree
          rw [hψ_eq] at hL hR
          have hgate_eq : C'.gates ⟨q, hq⟩ =
              let g := C.gates ⟨q + 1, Nat.succ_lt_succ hq⟩
              { lConst := xor g.lConst (g.lIn v && wConst)
                lIn := fun i => xor (if i = v then false else g.lIn i) (g.lIn v && wIn' i)
                lPrev := fun p =>
                  if hp : p.val < j0.val then
                    xor (g.lPrev ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (g.lIn v && wPrev ⟨p.val, hp⟩)
                  else
                    g.lPrev ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩
                rConst := xor g.rConst (g.rIn v && wConst)
                rIn := fun i => xor (if i = v then false else g.rIn i) (g.rIn v && wIn' i)
                rPrev := fun p =>
                  if hp : p.val < j0.val then
                    xor (g.rPrev ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (g.rIn v && wPrev ⟨p.val, hp⟩)
                  else
                    g.rPrev ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ } := by
            dsimp only [C']; simp [hlt]
          rw [hgate_eq]
          dsimp only
          rw [hL, hR]
    refine ⟨ψ, hψ_indep, C', fun x r => ?_⟩
    dsimp only
    rw [← hC (setCoord x v (ψ x)) r]
    unfold evalCircuit
    dsimp only
    let gOld : Fin (k + 1) → Bool := evalGates C (setCoord x v (ψ x))
    let gNew : Fin k → Bool := evalGates C' x
    have hg0 : gOld ⟨j0.val, j0.isLt⟩ = false := hj0_false x
    have hg_agree : ∀ p : Fin k,
        gNew p = gOld ⟨(skipIdx (k := k) ⟨j0.val, j0.isLt⟩ p).val,
                       (skipIdx (k := k) ⟨j0.val, j0.isLt⟩ p).isLt⟩ := by
      intro p
      dsimp only [gNew, gOld]
      rw [hgates x p.val p.isLt]
    have hψ_eq : xor wConst (xor (xorSum n (fun i => wIn' i && x i))
        (xorSum j0.val (fun p => wPrev p && gOld ⟨p.val, by omega⟩))) = ψ x := by
      dsimp only [ψ, gOld]
      congr 2
      apply xorSum_congr
      intro p
      rw [hprev_indep ⟨p.val, Nat.lt_trans p.isLt j0.isLt⟩ p.isLt x (ψ x)]
    have hO := subst_wire_eval v j0 (Nat.le_of_lt_succ j0.isLt)
      wConst wIn' wPrev
      (C.outputs r).oConst (C.outputs r).oIn (C.outputs r).oGate
      x gOld gNew hg0 hg_agree
    rw [hψ_eq] at hO
    have hout_eq : C'.outputs r =
        let o := C.outputs r
        { oConst := xor o.oConst (o.oIn v && wConst)
          oIn := fun i => xor (if i = v then false else o.oIn i) (o.oIn v && wIn' i)
          oGate := fun p =>
            if hp : p.val < j0.val then
              xor (o.oGate ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (o.oIn v && wPrev ⟨p.val, hp⟩)
            else
              o.oGate ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ } := rfl
    rw [hout_eq]
    dsimp only
    exact hO

/-! ## Section 4: Atomic TDD Unit Tests -/

/-- TDD Unit Test 1: A single 2-bit AND gate has exact multiplicative complexity `1`
    (`HasMC · 1` and `¬ HasMC · 0`). -/
theorem test_mc_single_and :
    HasMC (fun (_ : Fin 1) (x : BitString 2) => x ⟨0, by omega⟩ && x ⟨1, by omega⟩) 1 ∧
    ¬ HasMC (fun (_ : Fin 1) (x : BitString 2) => x ⟨0, by omega⟩ && x ⟨1, by omega⟩) 0 := by
  constructor
  · let C : BoolCircuit 2 1 1 := {
      gates := fun _ => {
        lConst := false
        lIn := fun i => decide (i.val = 0)
        lPrev := fun _ => false
        rConst := false
        rIn := fun i => decide (i.val = 1)
        rPrev := fun _ => false
      }
      outputs := fun _ => {
        oConst := false
        oIn := fun _ => false
        oGate := fun _ => true
      }
    }
    refine ⟨C, fun x r => ?_⟩
    dsimp only
    unfold evalCircuit
    dsimp only
    have hg : evalGates C x ⟨0, by omega⟩ = (x ⟨0, by omega⟩ && x ⟨1, by omega⟩) := by
      rw [evalGates_zero]
      simp [C, xorSum]
    have ho : (C.outputs r).oConst = false ∧
              (C.outputs r).oIn = (fun _ => false) ∧
              (C.outputs r).oGate = (fun _ => true) := ⟨rfl, rfl, rfl⟩
    rw [ho.1, ho.2.1, ho.2.2]
    simp only [xorSum, bool_false_xor, bool_xor_false, bool_false_and, bool_true_and]
    exact hg
  · intro h0
    have haff : IsAffine (fun x : BitString 2 => x ⟨0, by omega⟩ && x ⟨1, by omega⟩) :=
      (mc_zero_iff_all_affine _).mp h0 ⟨0, by omega⟩
    obtain ⟨c, a, hca⟩ := haff
    have h00 := hca (fun _ => false)
    have h10 := hca (fun i => decide (i.val = 0))
    have h01 := hca (fun i => decide (i.val = 1))
    have h11 := hca (fun _ => true)
    simp only [xorSum] at h00 h10 h01 h11
    cases hc : c <;> simp [hc] at h00 h10 h01 h11
    rw [h10, h01] at h11
    exact h11 rfl

/-- TDD Unit Test 2: The constant-zero function has multiplicative complexity `0`. -/
theorem test_mc_const_zero (n m : Nat) :
    HasMC (fun (_ : Fin m) (_ : BitString n) => false) 0 := by
  rw [mc_zero_iff_all_affine]
  intro _
  refine ⟨false, fun _ => false, fun _ => ?_⟩
  simp [xorSum_zero]

end QuadraticRigidity.BoolCircuit
