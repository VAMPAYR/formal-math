import QuadraticRigidity.Prelims
import QuadraticRigidity.BoolCircuit
import QuadraticRigidity.DicksonAndQuad
import QuadraticRigidity.CubicWitnesses

/-!
# Universal All-`n` Exterior Wedge Cubic Rigidity, Degree-3 MC Lower Bounds, and Symplectic Counting

Machine-checked formalization in pure core Lean 4 (`v4.28.0`, `Init` only,
zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).

## Main Definitions & Theorems
1. `bool_leibniz_and`, `bool_leibniz_and_shift`: Exact characteristic-2 discrete Boolean Leibniz rule.
2. `IsDegLe3`, `wedge4`, `quad_mul_fourth_deriv_eq_wedge4`: Exact 4th-derivative exterior wedge identity
   for products of arbitrary `QuadPoly n`.
3. `dicksonAlt`, `dickson_wedge_kernel_rank_ge_6`, `dickson_wedge_kernel_rank_4`:
   Universal all-`n` exterior wedge kernel classification at symplectic rank `≥ 6` (`ker = {0, ω_1}`)
   and symplectic rank `4` (`V_4`-localized 5-dimensional Pfaffian kernel).
4. `universal_rank6_cubic_product_collapse` (+ `IsQuad` wrapper):
   Every degree-`≤ 3` product `Q1 && Q2` where `altMat Q1` has `F_2`-rank `≥ 6` collapses to `Q1 && A`
   for an affine function `A`.
5. `HasCubicCodimGe`, `universal_mc3_cubic_divisibility`, `mc_ge_cd3_add_two`:
   Universal all-`n` `MC ≤ 3` cubic divisibility (`cd_3(f) ≤ 1`) and cubic-codimension lower bound
   `MC(f) ≥ cd_3(f) + 2` for `cd_3(f) ≥ 2`.
6. Kernel-verified applications: `tr6_x13_mc_eq_4`, `s6_circulant_mc_eq_4`, `tr7_x7_mc_ge_5`.
7. `dickson_symplectic_f2_count`: Exact weight `2^(2h+1) - 2^h` of the
   symplectic inner product on `BitString (h + 1) × BitString (h + 1)`.
-/

namespace QuadraticRigidity.CubicRigidity

open QuadraticRigidity.Prelims
open QuadraticRigidity.BoolCircuit
open QuadraticRigidity.DicksonAndQuad

/-! ## Section 1: Characteristic-2 Boolean Leibniz Rule, Directional Derivatives, and Degree Theory -/

/-- Exact characteristic-2 discrete Boolean Leibniz rule at `x`. -/
theorem bool_leibniz_and {n : Nat} (f g : BitString n → Bool) (v : Fin n) (x : BitString n) :
    deriv1 (fun z => f z && g z) v x =
      xor (xor (deriv1 f v x && g x) (f x && deriv1 g v x))
          (deriv1 f v x && deriv1 g v x) := by
  unfold deriv1
  dsimp only
  cases hx : x v
  · have h0 : setCoord x v false = x := by rw [← hx, setCoord_same]
    rw [h0]
    generalize f (setCoord x v true) = f1
    generalize f x = f0
    generalize g (setCoord x v true) = g1
    generalize g x = g0
    cases f1 <;> cases f0 <;> cases g1 <;> cases g0 <;> rfl
  · have h1 : setCoord x v true = x := by rw [← hx, setCoord_same]
    rw [h1]
    generalize f x = f1
    generalize f (setCoord x v false) = f0
    generalize g x = g1
    generalize g (setCoord x v false) = g0
    cases f1 <;> cases f0 <;> cases g1 <;> cases g0 <;> rfl

/-- Clean shift form of the characteristic-2 discrete Boolean Leibniz rule. -/
theorem bool_leibniz_and_shift {n : Nat} (f g : BitString n → Bool) (v : Fin n) (x : BitString n) :
    deriv1 (fun z => f z && g z) v x =
      xor (deriv1 f v x && g (setCoord x v false))
          (f (setCoord x v true) && deriv1 g v x) := by
  unfold deriv1
  dsimp only
  generalize f (setCoord x v true) = f1
  generalize f (setCoord x v false) = f0
  generalize g (setCoord x v true) = g1
  generalize g (setCoord x v false) = g0
  cases f1 <;> cases f0 <;> cases g1 <;> cases g0 <;> rfl

theorem setCoord_comm {n : Nat} (x : BitString n) {u v : Fin n} (huv : u ≠ v) (a b : Bool) :
    setCoord (setCoord x u a) v b = setCoord (setCoord x v b) u a := by
  funext t
  unfold setCoord
  by_cases htv : t = v
  · subst htv; simp [Ne.symm huv]
  · by_cases htu : t = u
    · subst htu; simp [htv]
    · simp [htv, htu]

theorem deriv1_setCoord_self {n : Nat} (f : BitString n → Bool) (v : Fin n)
    (b : Bool) (x : BitString n) :
    deriv1 f v (setCoord x v b) = deriv1 f v x := by
  unfold deriv1
  rw [setCoord_idem, setCoord_idem]

theorem deriv1_setCoord_ne {n : Nat} (f : BitString n → Bool) {u v : Fin n} (huv : u ≠ v)
    (b : Bool) (x : BitString n) :
    deriv1 (fun z => f (setCoord z u b)) v x = deriv1 f v (setCoord x u b) := by
  unfold deriv1
  dsimp only
  rw [setCoord_comm x (Ne.symm huv) true b, setCoord_comm x (Ne.symm huv) false b]

theorem deriv1_self_zero {n : Nat} (f : BitString n → Bool) (v : Fin n) (x : BitString n) :
    deriv1 (deriv1 f v) v x = false := by
  unfold deriv1
  rw [setCoord_idem, setCoord_idem, setCoord_idem, setCoord_idem, bool_xor_self]

theorem deriv1_comm {n : Nat} (f : BitString n → Bool) (u v : Fin n) (x : BitString n) :
    deriv1 (deriv1 f u) v x = deriv1 (deriv1 f v) u x := by
  by_cases huv : u = v
  · subst huv; rfl
  · unfold deriv1
    rw [setCoord_comm x (Ne.symm huv) true true,
        setCoord_comm x (Ne.symm huv) true false,
        setCoord_comm x (Ne.symm huv) false true,
        setCoord_comm x (Ne.symm huv) false false]
    exact bool_xor_four_swap _ _ _ _

theorem deriv1_and_const_left {n : Nat} (c : Bool) (f : BitString n → Bool) (v : Fin n)
    (x : BitString n) :
    deriv1 (fun z => c && f z) v x = (c && deriv1 f v x) := by
  unfold deriv1
  exact (bool_and_xor_left c _ _).symm

theorem deriv1_and_const_right {n : Nat} (f : BitString n → Bool) (c : Bool) (v : Fin n)
    (x : BitString n) :
    deriv1 (fun z => f z && c) v x = (deriv1 f v x && c) := by
  unfold deriv1
  exact (bool_and_xor_right _ _ c).symm

/-- Directional derivative `D_v f(x) = f(x ⊕ v) ⊕ f(x)` over `F_2^n`. -/
def dirDeriv {n : Nat} (f : BitString n → Bool) (v x : BitString n) : Bool :=
  xor (f (xorVec x v)) (f x)

theorem xorVec_zero_right {n : Nat} (x : BitString n) : xorVec x (zeroBit n) = x := by
  funext i; exact bool_xor_false (x i)

theorem xorVec_zero_left {n : Nat} (x : BitString n) : xorVec (zeroBit n) x = x := by
  funext i; exact bool_false_xor (x i)

theorem xorVec_comm {n : Nat} (x y : BitString n) : xorVec x y = xorVec y x := by
  funext i; exact bool_xor_comm (x i) (y i)

theorem xorVec_assoc {n : Nat} (x y z : BitString n) :
    xorVec (xorVec x y) z = xorVec x (xorVec y z) := by
  funext i; exact bool_xor_assoc (x i) (y i) (z i)

theorem xorVec_self {n : Nat} (x : BitString n) : xorVec x x = zeroBit n := by
  funext i; exact bool_xor_self (x i)

theorem xorVec_unitBit {n : Nat} (x : BitString n) (v : Fin n) :
    xorVec x (unitBit v) = setCoord x v (!x v) := by
  funext i
  unfold xorVec unitBit setCoord
  by_cases hi : i = v
  · subst hi; cases x i <;> simp
  · simp [hi]

theorem dirDeriv_congr {n : Nat} {f g : BitString n → Bool} (h : ∀ x, f x = g x)
    (v x : BitString n) :
    dirDeriv f v x = dirDeriv g v x := by
  unfold dirDeriv; rw [h, h]

theorem dirDeriv_zero {n : Nat} (f : BitString n → Bool) (x : BitString n) :
    dirDeriv f (zeroBit n) x = false := by
  unfold dirDeriv; rw [xorVec_zero_right, bool_xor_self]

theorem dirDeriv_const {n : Nat} (c : Bool) (v x : BitString n) :
    dirDeriv (fun _ => c) v x = false := by
  unfold dirDeriv; exact bool_xor_self c

theorem dirDeriv_xor {n : Nat} (f g : BitString n → Bool) (v x : BitString n) :
    dirDeriv (fun z => xor (f z) (g z)) v x = xor (dirDeriv f v x) (dirDeriv g v x) := by
  unfold dirDeriv; exact bool_xor_four_swap _ _ _ _

theorem dirDeriv_unitBit {n : Nat} (f : BitString n → Bool) (v : Fin n) (x : BitString n) :
    dirDeriv f (unitBit v) x = deriv1 f v x := by
  unfold dirDeriv deriv1
  rw [xorVec_unitBit]
  cases hx : x v
  · have h0 : setCoord x v false = x := by rw [← hx, setCoord_same]
    simp [h0]
  · have h1 : setCoord x v true = x := by rw [← hx, setCoord_same]
    simp [h1, bool_xor_comm]

theorem dirDeriv_comm {n : Nat} (f : BitString n → Bool) (u v x : BitString n) :
    dirDeriv (dirDeriv f u) v x = dirDeriv (dirDeriv f v) u x := by
  unfold dirDeriv
  rw [xorVec_assoc, xorVec_comm v u, ← xorVec_assoc]
  exact bool_xor_four_swap _ _ _ _

/-- Exact telescoping identity for directional derivatives along `u ⊕ v`. -/
theorem dirDeriv_xorVec {n : Nat} (f : BitString n → Bool) (u v x : BitString n) :
    dirDeriv f (xorVec u v) x = xor (dirDeriv f u (xorVec x v)) (dirDeriv f v x) := by
  unfold dirDeriv
  rw [xorVec_assoc, xorVec_comm v u]
  generalize f (xorVec x (xorVec u v)) = A
  generalize f (xorVec x v) = B
  generalize f x = C
  cases A <;> cases B <;> cases C <;> rfl

theorem evalAffine_xorVec {n' n : Nat} (T : AffineMap n' n) (y v : BitString n') :
    evalAffine T (xorVec y v) = xorVec (evalAffine T y) (mulVec T.M v) := by
  funext i
  unfold evalAffine xorVec mulVec
  rw [dotProd_xor_right, bool_xor_assoc]

theorem dirDeriv_comp_affineMap {n' n : Nat} (T : AffineMap n' n) (f : BitString n → Bool)
    (v y : BitString n') :
    dirDeriv (fun z => f (evalAffine T z)) v y =
      dirDeriv f (mulVec T.M v) (evalAffine T y) := by
  unfold dirDeriv
  dsimp only
  rw [evalAffine_xorVec]

/-- Directional degree bound: all `(d + 1)`-st iterated directional derivatives vanish. -/
def HasDirDegLe : Nat → {n : Nat} → (BitString n → Bool) → Prop
  | 0, _, f => ∀ v x, dirDeriv f v x = false
  | d + 1, _, f => ∀ v, HasDirDegLe d (dirDeriv f v)

/-- Coordinate degree bound: all `(d + 1)`-st iterated coordinate derivatives `deriv1` vanish. -/
def CoordDegLe : Nat → {n : Nat} → (BitString n → Bool) → Prop
  | 0, _, f => ∀ i x, deriv1 f i x = false
  | d + 1, _, f => ∀ i, CoordDegLe d (deriv1 f i)

theorem hasDirDegLe_congr : ∀ {d n : Nat} {f g : BitString n → Bool},
    (∀ x, f x = g x) → HasDirDegLe d f → HasDirDegLe d g
  | 0, _, _, _, hfg, hf => fun v x => by rw [← dirDeriv_congr hfg v x]; exact hf v x
  | _ + 1, _, _, _, hfg, hf => fun v =>
      hasDirDegLe_congr (fun x => dirDeriv_congr hfg v x) (hf v)

theorem hasDirDegLe_xor : ∀ {d n : Nat} {f g : BitString n → Bool},
    HasDirDegLe d f → HasDirDegLe d g → HasDirDegLe d (fun x => xor (f x) (g x))
  | 0, _, _, _, hf, hg => fun v x => by rw [dirDeriv_xor, hf v x, hg v x]; rfl
  | _ + 1, _, _, _, hf, hg => fun v =>
      hasDirDegLe_congr (fun x => (dirDeriv_xor _ _ v x).symm)
        (hasDirDegLe_xor (hf v) (hg v))

theorem hasDirDegLe_translate : ∀ {d n : Nat} {f : BitString n → Bool} (w : BitString n),
    HasDirDegLe d f → HasDirDegLe d (fun x => f (xorVec x w))
  | 0, _, f, w, hf => fun v x => by
      have h : dirDeriv (fun z => f (xorVec z w)) v x = dirDeriv f v (xorVec x w) := by
        unfold dirDeriv; dsimp only; rw [xorVec_assoc, xorVec_comm v w, ← xorVec_assoc]
      rw [h]; exact hf v (xorVec x w)
  | _ + 1, _, f, w, hf => fun v => by
      have h : ∀ x, dirDeriv (fun z => f (xorVec z w)) v x = dirDeriv f v (xorVec x w) := by
        intro x; unfold dirDeriv; dsimp only; rw [xorVec_assoc, xorVec_comm v w, ← xorVec_assoc]
      exact hasDirDegLe_congr (fun x => (h x).symm) (hasDirDegLe_translate w (hf v))

theorem hasDirDegLe_const : ∀ (d : Nat) {n : Nat} (c : Bool),
    HasDirDegLe d (fun _ : BitString n => c)
  | 0, _, c => fun v x => dirDeriv_const c v x
  | d + 1, _, c => fun v =>
      hasDirDegLe_congr (fun x => (dirDeriv_const c v x).symm) (hasDirDegLe_const d false)

theorem hasDirDegLe_succ : ∀ {d n : Nat} {f : BitString n → Bool},
    HasDirDegLe d f → HasDirDegLe (d + 1) f
  | 0, _, _, hf => fun v =>
      hasDirDegLe_congr (fun x => (hf v x).symm) (hasDirDegLe_const 0 false)
  | _ + 1, _, _, hf => fun v => hasDirDegLe_succ (hf v)

theorem hasDirDegLe_comp_affineMap : ∀ {d n' n : Nat} (T : AffineMap n' n)
    {f : BitString n → Bool},
    HasDirDegLe d f → HasDirDegLe d (fun y => f (evalAffine T y))
  | 0, _, _, T, _, hf => fun v y => by
      rw [dirDeriv_comp_affineMap]; exact hf (mulVec T.M v) (evalAffine T y)
  | _ + 1, _, _, T, _, hf => fun v =>
      hasDirDegLe_congr (fun y => (dirDeriv_comp_affineMap T _ v y).symm)
        (hasDirDegLe_comp_affineMap T (hf (mulVec T.M v)))

/-- Prefix truncation of a bitstring `v : BitString n`. -/
def truncBits {n : Nat} (v : BitString n) (k : Nat) : BitString n :=
  fun t => if t.val < k then v t else false

theorem truncBits_zero {n : Nat} (v : BitString n) : truncBits v 0 = zeroBit n := by
  funext t; unfold truncBits zeroBit; simp

theorem truncBits_full {n : Nat} (v : BitString n) : truncBits v n = v := by
  funext t; unfold truncBits; simp [t.isLt]

theorem truncBits_succ {n : Nat} (v : BitString n) {k : Nat} (hk : k < n) :
    truncBits v (k + 1) =
      xorVec (if v ⟨k, hk⟩ then unitBit ⟨k, hk⟩ else zeroBit n) (truncBits v k) := by
  funext t
  unfold truncBits xorVec unitBit zeroBit
  by_cases htk : t.val < k
  · have hlt : t.val < k + 1 := Nat.lt_succ_of_lt htk
    have hne : t ≠ ⟨k, hk⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
    cases v ⟨k, hk⟩ <;> simp [htk, hlt, hne]
  · by_cases hteq : t.val = k
    · have heq : t = ⟨k, hk⟩ := Fin.ext hteq
      subst heq
      have hlt : k < k + 1 := Nat.lt_succ_self k
      cases hv : v ⟨k, hk⟩ <;> simp [htk, hlt]
    · have hgt : ¬ (t.val < k + 1) := by omega
      have hne : t ≠ ⟨k, hk⟩ := fun e => hteq (congrArg Fin.val e)
      cases v ⟨k, hk⟩ <;> simp [htk, hgt, hne]

theorem hasDirDegLe_of_coordDegLe : ∀ {d n : Nat} {f : BitString n → Bool},
    CoordDegLe d f → HasDirDegLe d f
  | 0, n, f, hf => by
      intro v x
      have hpref : ∀ (k : Nat), k ≤ n → dirDeriv f (truncBits v k) x = false := by
        intro k
        induction k with
        | zero =>
          intro _; rw [truncBits_zero, dirDeriv_zero]
        | succ k ih =>
          intro hk
          rw [truncBits_succ v hk, dirDeriv_xorVec]
          rw [ih (Nat.le_of_succ_le hk), bool_xor_false]
          cases v ⟨k, hk⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact dirDeriv_zero f _
          · simp only [↓reduceIte]; rw [dirDeriv_unitBit]; exact hf ⟨k, hk⟩ _
      rw [← truncBits_full v]
      exact hpref n (Nat.le_refl n)
  | d + 1, n, f, hf => by
      intro v
      have hunit : ∀ i : Fin n, HasDirDegLe d (dirDeriv f (unitBit i)) := fun i =>
        hasDirDegLe_congr (fun x => (dirDeriv_unitBit f i x).symm)
          (hasDirDegLe_of_coordDegLe (hf i))
      have hpref : ∀ (k : Nat), k ≤ n → HasDirDegLe d (dirDeriv f (truncBits v k)) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine hasDirDegLe_congr (fun x => ?_) (hasDirDegLe_const d false)
          rw [truncBits_zero, dirDeriv_zero]
        | succ k ih =>
          intro hk
          have hstep : ∀ x, dirDeriv f (truncBits v (k + 1)) x =
              xor (dirDeriv f (if v ⟨k, hk⟩ then unitBit ⟨k, hk⟩ else zeroBit n)
                     (xorVec x (truncBits v k)))
                  (dirDeriv f (truncBits v k) x) := fun x => by
            rw [truncBits_succ v hk, dirDeriv_xorVec]
          refine hasDirDegLe_congr (fun x => (hstep x).symm) ?_
          apply hasDirDegLe_xor
          · apply hasDirDegLe_translate (truncBits v k)
            cases v ⟨k, hk⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact hasDirDegLe_congr (fun x => (dirDeriv_zero f x).symm)
                (hasDirDegLe_const d false)
            · simp only [↓reduceIte]; exact hunit ⟨k, hk⟩
          · exact ih (Nat.le_of_succ_le hk)
      rw [← truncBits_full v]
      exact hpref n (Nat.le_refl n)

theorem coordDegLe_congr : ∀ {d n : Nat} {g1 g2 : BitString n → Bool},
    (∀ x, g1 x = g2 x) → CoordDegLe d g1 → CoordDegLe d g2
  | 0, _, _, _, h12, hg => fun i x => by rw [← deriv1_congr h12 i x]; exact hg i x
  | _ + 1, _, _, _, h12, hg => fun i =>
      coordDegLe_congr (fun x => deriv1_congr h12 i x) (hg i)

theorem coordDegLe_of_hasDirDegLe : ∀ {d n : Nat} {f : BitString n → Bool},
    HasDirDegLe d f → CoordDegLe d f
  | 0, _, f, hf => fun i x => by rw [← dirDeriv_unitBit]; exact hf (unitBit i) x
  | _ + 1, _, f, hf => fun i =>
      coordDegLe_congr (fun x => dirDeriv_unitBit f i x)
        (coordDegLe_of_hasDirDegLe (hf (unitBit i)))

theorem hasDirDegLe_iff_coordDegLe {d n : Nat} (f : BitString n → Bool) :
    HasDirDegLe d f ↔ CoordDegLe d f :=
  ⟨coordDegLe_of_hasDirDegLe, hasDirDegLe_of_coordDegLe⟩

theorem const_of_hasDirDegLe_0 {n : Nat} {f : BitString n → Bool} (h : HasDirDegLe 0 f)
    (x : BitString n) : f x = f (zeroBit n) := by
  have hx := h x (zeroBit n)
  unfold dirDeriv at hx
  rw [xorVec_zero_left] at hx
  cases h1 : f x <;> cases h2 : f (zeroBit n) <;> simp [h1, h2] at hx ⊢

theorem isAffine_iff_second_deriv_zero {n : Nat} (f : BitString n → Bool) :
    IsAffine f ↔ ∀ a b : Fin n, ∀ x : BitString n, deriv1 (deriv1 f b) a x = false := by
  constructor
  · intro hf a b x
    exact deriv1_deriv1_affine hf a b x
  · intro h2
    have hdir1 : HasDirDegLe 1 f := hasDirDegLe_of_coordDegLe (d := 1) (fun b a x => h2 a b x)
    let c := f (zeroBit n)
    let a : Fin n → Bool := fun i => deriv1 f i (zeroBit n)
    let g : BitString n → Bool := fun x => xor (f x) (xor c (xorSum n (fun i => a i && x i)))
    have hg_d1 : ∀ v x, deriv1 g v x = false := by
      intro v x
      dsimp only [g]
      rw [deriv1_xor, deriv1_linear]
      have hconst : deriv1 f v x = deriv1 f v (zeroBit n) := by
        have hv : HasDirDegLe 0 (deriv1 f v) :=
          hasDirDegLe_congr (fun z => dirDeriv_unitBit f v z) (hdir1 (unitBit v))
        exact const_of_hasDirDegLe_0 hv x
      rw [hconst]
      exact bool_xor_self _
    have hg0 : HasDirDegLe 0 g := hasDirDegLe_of_coordDegLe (d := 0) hg_d1
    have hg_zero : g (zeroBit n) = false := by
      dsimp only [g, c]
      have hs : xorSum n (fun i => a i && zeroBit n i) = false :=
        Eq.trans (xorSum_congr (fun i => bool_and_false _)) (xorSum_zero n)
      rw [hs, bool_xor_false, bool_xor_self]
    refine ⟨c, a, fun x => ?_⟩
    have hgx : g x = false := (const_of_hasDirDegLe_0 hg0 x).trans hg_zero
    dsimp only [g] at hgx
    cases hfx : f x <;> cases hax : xor c (xorSum n (fun i => a i && x i)) <;>
      simp [hfx, hax] at hgx ⊢

theorem isQuad_iff_third_deriv_zero {n : Nat} (f : BitString n → Bool) :
    IsQuad f ↔ ∀ a b c : Fin n, ∀ x : BitString n, deriv1 (deriv1 (deriv1 f c) b) a x = false := by
  constructor
  · intro hf a b c x
    exact quad_third_deriv_zero hf a b c x
  · intro h3
    have hdir2 : HasDirDegLe 2 f := hasDirDegLe_of_coordDegLe (d := 2) (fun c b a x => h3 a b c x)
    let Q : QuadPoly n := {
      const := f (zeroBit n)
      lin := fun i => deriv1 f i (zeroBit n)
      quad := fun i j => deriv1 (deriv1 f j) i (zeroBit n)
    }
    let h : BitString n → Bool := fun x => xor (f x) (evalQuad Q x)
    have hh_d2 : ∀ b a x, deriv1 (deriv1 h b) a x = false := by
      intro b a x
      have h1 : ∀ z, deriv1 h b z = xor (deriv1 f b z) (deriv1 (evalQuad Q) b z) :=
        fun z => deriv1_xor f (evalQuad Q) b z
      rw [deriv1_congr h1 a x, deriv1_xor, evalQuad_secondDeriv]
      have hconst : deriv1 (deriv1 f b) a x = deriv1 (deriv1 f b) a (zeroBit n) := by
        have hba : HasDirDegLe 0 (deriv1 (deriv1 f b) a) := by
          have hb : HasDirDegLe 1 (deriv1 f b) :=
            hasDirDegLe_congr (fun z => dirDeriv_unitBit f b z) (hdir2 (unitBit b))
          exact hasDirDegLe_congr (fun z => dirDeriv_unitBit (deriv1 f b) a z) (hb (unitBit a))
        exact const_of_hasDirDegLe_0 hba x
      rw [hconst]
      unfold altMat
      dsimp only [Q]
      by_cases hlt1 : b.val < a.val
      · simp only [hlt1, ↓reduceIte]
        rw [deriv1_comm f b a (zeroBit n), bool_xor_self]
      · by_cases hlt2 : a.val < b.val
        · simp only [hlt1, hlt2, ↓reduceIte, bool_xor_self]
        · have heq : a = b := Fin.ext (by omega)
          subst heq
          simp only [hlt1, ↓reduceIte, deriv1_self_zero, bool_xor_self]
    have hh_aff : IsAffine h := (isAffine_iff_second_deriv_zero h).mpr (fun a b x => hh_d2 b a x)
    have hh_d1 : ∀ v x, deriv1 h v x = false := by
      intro v x
      obtain ⟨k, hk⟩ := deriv1_affine_const hh_aff v
      rw [hk x, ← hk (zeroBit n)]
      dsimp only [h]
      rw [deriv1_xor, evalQuad_partialDeriv]
      have hs : xorSum n (fun k => altMat Q v k && zeroBit n k) = false :=
        Eq.trans (xorSum_congr (fun k => bool_and_false _)) (xorSum_zero n)
      rw [hs, bool_xor_false]
      exact bool_xor_self _
    have hh0 : HasDirDegLe 0 h := hasDirDegLe_of_coordDegLe (d := 0) hh_d1
    have hh_zero : h (zeroBit n) = false := by
      dsimp only [h]
      rw [evalQuad_zero]
      exact bool_xor_self _
    refine ⟨Q, fun x => ?_⟩
    have hhx : h x = false := (const_of_hasDirDegLe_0 hh0 x).trans hh_zero
    dsimp only [h] at hhx
    cases hfx : f x <;> cases hqx : evalQuad Q x <;> simp [hfx, hqx] at hhx ⊢

theorem isQuad_iff_hasDirDegLe_2 {n : Nat} (f : BitString n → Bool) :
    IsQuad f ↔ HasDirDegLe 2 f := by
  rw [isQuad_iff_third_deriv_zero, hasDirDegLe_iff_coordDegLe]
  constructor
  · intro h c b a x; exact h a b c x
  · intro h a b c x; exact h c b a x

/-- Algebraic degree at most 3 characterized by vanishing of all 4th discrete partial derivatives. -/
def IsDegLe3 {n : Nat} (f : BitString n → Bool) : Prop :=
  ∀ a b c d : Fin n, ∀ x : BitString n,
    deriv1 (deriv1 (deriv1 (deriv1 f d) c) b) a x = false

theorem isDegLe3_iff_hasDirDegLe_3 {n : Nat} (f : BitString n → Bool) :
    IsDegLe3 f ↔ HasDirDegLe 3 f := by
  rw [hasDirDegLe_iff_coordDegLe]
  constructor
  · intro h d c b a x; exact h a b c d x
  · intro h a b c d x; exact h d c b a x

theorem isDegLe3_congr {n : Nat} {f g : BitString n → Bool} (h : ∀ x, f x = g x)
    (hf : IsDegLe3 f) : IsDegLe3 g :=
  (isDegLe3_iff_hasDirDegLe_3 g).mpr
    (hasDirDegLe_congr h ((isDegLe3_iff_hasDirDegLe_3 f).mp hf))

theorem isDegLe3_of_isQuad {n : Nat} {f : BitString n → Bool} (hf : IsQuad f) : IsDegLe3 f :=
  (isDegLe3_iff_hasDirDegLe_3 f).mpr (hasDirDegLe_succ ((isQuad_iff_hasDirDegLe_2 f).mp hf))

theorem isDegLe3_of_isAffine {n : Nat} {f : BitString n → Bool} (hf : IsAffine f) : IsDegLe3 f :=
  isDegLe3_of_isQuad (isQuad_of_isAffine hf)

theorem isDegLe3_const {n : Nat} (c : Bool) : IsDegLe3 (fun _ : BitString n => c) :=
  isDegLe3_of_isAffine (isAffine_const c)

theorem isDegLe3_xor {n : Nat} {f g : BitString n → Bool}
    (hf : IsDegLe3 f) (hg : IsDegLe3 g) : IsDegLe3 (fun x => xor (f x) (g x)) :=
  (isDegLe3_iff_hasDirDegLe_3 _).mpr
    (hasDirDegLe_xor ((isDegLe3_iff_hasDirDegLe_3 f).mp hf)
                     ((isDegLe3_iff_hasDirDegLe_3 g).mp hg))

theorem isDegLe3_and_const {n : Nat} (k : Bool) {f : BitString n → Bool} (hf : IsDegLe3 f) :
    IsDegLe3 (fun x => k && f x) := by
  cases k
  · exact isDegLe3_congr (fun _ => rfl) (isDegLe3_const false)
  · exact isDegLe3_congr (fun _ => rfl) hf

theorem isDegLe3_comp_affineMap {n' n : Nat} (T : AffineMap n' n)
    {f : BitString n → Bool} (hf : IsDegLe3 f) :
    IsDegLe3 (fun y => f (evalAffine T y)) :=
  (isDegLe3_iff_hasDirDegLe_3 _).mpr
    (hasDirDegLe_comp_affineMap T ((isDegLe3_iff_hasDirDegLe_3 f).mp hf))

theorem isDegLe3_comp_affineEquiv {n : Nat} (T : F2AffineEquiv n)
    {f : BitString n → Bool} (hf : IsDegLe3 f) :
    IsDegLe3 (fun x => f (T.toFun x)) :=
  isDegLe3_congr (fun x => by rw [T.toFun_eq_evalAffine x])
    (isDegLe3_comp_affineMap T.toAffineMap hf)

/-! ## Section 2: Exterior Wedge Pairing and Exact 4th Derivative of Quadratic Products -/

/-- Exterior wedge pairing of two alternating `F_2` matrices on a 4-tuple `(a, b, c, d)`. -/
def wedge4 {n : Nat} (A B : F2Matrix n n) (a b c d : Fin n) : Bool :=
  xor (xor (xor (A a b && B c d) (A a c && B b d))
           (xor (A a d && B b c) (A c d && B a b)))
      (xor (A b d && B a c) (A b c && B a d))

/-- Predicate that four elements are pairwise distinct. -/
def PairwiseDistinct {α : Type} (a b c d : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

theorem wedge4_comm {n : Nat} (A B : F2Matrix n n) (a b c d : Fin n) :
    wedge4 A B a b c d = wedge4 B A a b c d := by
  unfold wedge4
  generalize A a b = a1; generalize B c d = b1
  generalize A a c = a2; generalize B b d = b2
  generalize A a d = a3; generalize B b c = b3
  generalize A c d = a4; generalize B a b = b4
  generalize A b d = a5; generalize B a c = b5
  generalize A b c = a6; generalize B a d = b6
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;>
    cases a4 <;> cases b4 <;> cases a5 <;> cases b5 <;> cases a6 <;> cases b6 <;> rfl

theorem wedge4_self {n : Nat} (A : F2Matrix n n) (a b c d : Fin n) :
    wedge4 A A a b c d = false := by
  unfold wedge4
  generalize A a b = t1; generalize A c d = t2
  generalize A a c = t3; generalize A b d = t4
  generalize A a d = t5; generalize A b c = t6
  cases t1 <;> cases t2 <;> cases t3 <;> cases t4 <;> cases t5 <;> cases t6 <;> rfl

theorem wedge4_xor_left {n : Nat} (A1 A2 B : F2Matrix n n) (a b c d : Fin n) :
    wedge4 (fun i j => xor (A1 i j) (A2 i j)) B a b c d =
      xor (wedge4 A1 B a b c d) (wedge4 A2 B a b c d) := by
  unfold wedge4
  simp only [bool_and_xor_right]
  generalize (A1 a b && B c d) = x1; generalize (A2 a b && B c d) = y1
  generalize (A1 a c && B b d) = x2; generalize (A2 a c && B b d) = y2
  generalize (A1 a d && B b c) = x3; generalize (A2 a d && B b c) = y3
  generalize (A1 c d && B a b) = x4; generalize (A2 c d && B a b) = y4
  generalize (A1 b d && B a c) = x5; generalize (A2 b d && B a c) = y5
  generalize (A1 b c && B a d) = x6; generalize (A2 b c && B a d) = y6
  rw [bool_xor_four_swap x1 y1 x2 y2, bool_xor_four_swap x3 y3 x4 y4,
      bool_xor_four_swap x5 y5 x6 y6,
      bool_xor_four_swap (xor x1 x2) (xor y1 y2) (xor x3 x4) (xor y3 y4),
      bool_xor_four_swap (xor (xor x1 x2) (xor x3 x4)) (xor (xor y1 y2) (xor y3 y4)) (xor x5 x6) (xor y5 y6)]

theorem wedge4_xor_right {n : Nat} (A B1 B2 : F2Matrix n n) (a b c d : Fin n) :
    wedge4 A (fun i j => xor (B1 i j) (B2 i j)) a b c d =
      xor (wedge4 A B1 a b c d) (wedge4 A B2 a b c d) := by
  rw [wedge4_comm, wedge4_xor_left, wedge4_comm B1 A, wedge4_comm B2 A]

theorem wedge4_and_const_left {n : Nat} (k : Bool) (A B : F2Matrix n n) (a b c d : Fin n) :
    wedge4 (fun i j => k && A i j) B a b c d = (k && wedge4 A B a b c d) := by
  cases k
  · simp [wedge4]
  · simp [wedge4]

theorem wedge4_and_const_right {n : Nat} (k : Bool) (A B : F2Matrix n n) (a b c d : Fin n) :
    wedge4 A (fun i j => k && B i j) a b c d = (k && wedge4 A B a b c d) := by
  rw [wedge4_comm, wedge4_and_const_left, wedge4_comm]

theorem wedge4_eq_false_of_dup {n : Nat} {A B : F2Matrix n n}
    (hAd : ∀ i, A i i = false) (hAs : ∀ i j, A i j = A j i)
    (hBd : ∀ i, B i i = false) (hBs : ∀ i j, B i j = B j i)
    {a b c d : Fin n} (hdup : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
    wedge4 A B a b c d = false := by
  unfold wedge4
  rcases hdup with h | h | h | h | h | h
  · subst h
    rw [hAd a, hBd a]; simp only [bool_false_and, bool_and_false, bool_false_xor, bool_xor_false]
    generalize (A a c && B a d) = u; generalize (A a d && B a c) = v
    cases u <;> cases v <;> rfl
  · subst h
    rw [hAd a, hBd a]; simp only [bool_false_and, bool_and_false, bool_false_xor, bool_xor_false]
    rw [hAs b a, hBs b a]
    generalize (A a b && B a d) = u; generalize (A a d && B a b) = v
    cases u <;> cases v <;> rfl
  · subst h
    rw [hAd a, hBd a]; simp only [bool_false_and, bool_and_false, bool_false_xor, bool_xor_false]
    rw [hAs c a, hBs c a, hAs b a, hBs b a]
    generalize (A a b && B a c) = u; generalize (A a c && B a b) = v
    cases u <;> cases v <;> rfl
  · subst h
    rw [hAd b, hBd b]; simp only [bool_false_and, bool_and_false, bool_false_xor, bool_xor_false]
    generalize (A a b && B b d) = u; generalize (A b d && B a b) = v
    cases u <;> cases v <;> rfl
  · subst h
    rw [hAd b, hBd b]; simp only [bool_false_and, bool_and_false, bool_false_xor, bool_xor_false]
    rw [hAs c b, hBs c b]
    generalize (A a b && B b c) = u; generalize (A b c && B a b) = v
    cases u <;> cases v <;> rfl
  · subst h
    rw [hAd c, hBd c]; simp only [bool_false_and, bool_and_false, bool_false_xor, bool_xor_false]
    rw [hAs b c, hBs b c]
    generalize (A a c && B c b) = u; generalize (A c b && B a c) = v
    cases u <;> cases v <;> rfl

/-- Helper: 3rd derivative of `(affine) && (quadratic)` on pairwise distinct coordinates `a, b, c`. -/
theorem deriv3_const1_mul_const2 {n : Nat}
    {h1 h2 : BitString n → Bool} {α : Fin n → Bool} {β : Fin n → Fin n → Bool}
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hh1 : ∀ v ∈ [a, b, c], ∀ x, deriv1 h1 v x = α v)
    (hh2 : ∀ u ∈ [a, b, c], ∀ v ∈ [a, b, c], ∀ x, deriv1 (deriv1 h2 v) u x = β v u)
    (x : BitString n) :
    deriv1 (deriv1 (deriv1 (fun z => h1 z && h2 z) c) b) a x =
      xor (xor (α c && β b a) (α b && β c a)) (α a && β c b) := by
  have ha1 : ∀ z, deriv1 h1 a z = α a := hh1 a (by simp)
  have hb1 : ∀ z, deriv1 h1 b z = α b := hh1 b (by simp)
  have hc1 : ∀ z, deriv1 h1 c z = α c := hh1 c (by simp)
  have hstep1 : ∀ z, deriv1 (fun w => h1 w && h2 w) c z =
      xor (α c && h2 (setCoord z c false))
          (h1 (setCoord z c true) && deriv1 h2 c z) := by
    intro z
    rw [bool_leibniz_and_shift, hc1 z]
  have hstep2 : ∀ z, deriv1 (deriv1 (fun w => h1 w && h2 w) c) b z =
      xor (α c && deriv1 h2 b (setCoord z c false))
          (xor (α b && deriv1 h2 c (setCoord z b false))
               (h1 (setCoord (setCoord z b true) c true) && β c b)) := by
    intro z
    rw [deriv1_congr hstep1 b z, deriv1_xor, deriv1_and_const_left,
        deriv1_setCoord_ne h2 (Ne.symm hbc) false z,
        bool_leibniz_and_shift, deriv1_setCoord_ne h1 (Ne.symm hbc) true z,
        hb1 (setCoord z c true), hh2 b (by simp) c (by simp) z]
  rw [deriv1_congr hstep2 a x, deriv1_xor, deriv1_xor,
      deriv1_and_const_left, deriv1_and_const_left, deriv1_and_const_right,
      deriv1_setCoord_ne (deriv1 h2 b) (Ne.symm hac) false x,
      hh2 a (by simp) b (by simp) (setCoord x c false),
      deriv1_setCoord_ne (deriv1 h2 c) (Ne.symm hab) false x,
      hh2 a (by simp) c (by simp) (setCoord x b false),
      deriv1_setCoord_ne (fun w => h1 (setCoord w c true)) (Ne.symm hab) true x,
      deriv1_setCoord_ne h1 (Ne.symm hac) true (setCoord x b true),
      ha1 (setCoord (setCoord x b true) c true),
      bool_xor_assoc]

/-- Exact 4th-derivative exterior wedge identity for products of arbitrary `QuadPoly n`. -/
theorem quad_mul_fourth_deriv_eq_wedge4 {n : Nat} (Q1 Q2 : QuadPoly n)
    (a b c d : Fin n) (x : BitString n) :
    deriv1 (deriv1 (deriv1 (deriv1 (fun z => evalQuad Q1 z && evalQuad Q2 z) d) c) b) a x =
      wedge4 (altMat Q1) (altMat Q2) a b c d := by
  by_cases hpd : PairwiseDistinct a b c d
  · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hpd
    have h1 : ∀ z, deriv1 (fun w => evalQuad Q1 w && evalQuad Q2 w) d z =
        xor (deriv1 (evalQuad Q1) d z && evalQuad Q2 (setCoord z d false))
            (deriv1 (evalQuad Q2) d z && evalQuad Q1 (setCoord z d true)) := by
      intro z
      rw [bool_leibniz_and_shift, bool_and_comm (evalQuad Q1 (setCoord z d true))]
    have h2 : ∀ z, deriv1 (deriv1 (fun w => evalQuad Q1 w && evalQuad Q2 w) d) c z =
        xor (deriv1 (fun w => deriv1 (evalQuad Q1) d w && evalQuad Q2 (setCoord w d false)) c z)
            (deriv1 (fun w => deriv1 (evalQuad Q2) d w && evalQuad Q1 (setCoord w d true)) c z) :=
      fun z => by rw [deriv1_congr h1 c z, deriv1_xor]
    have h3 : ∀ z, deriv1 (deriv1 (deriv1 (fun w => evalQuad Q1 w && evalQuad Q2 w) d) c) b z =
        xor (deriv1 (deriv1 (fun w => deriv1 (evalQuad Q1) d w && evalQuad Q2 (setCoord w d false)) c) b z)
            (deriv1 (deriv1 (fun w => deriv1 (evalQuad Q2) d w && evalQuad Q1 (setCoord w d true)) c) b z) :=
      fun z => by rw [deriv1_congr h2 b z, deriv1_xor]
    rw [deriv1_congr h3 a x, deriv1_xor]
    have hterm1 :
        deriv1 (deriv1 (deriv1 (fun w => deriv1 (evalQuad Q1) d w && evalQuad Q2 (setCoord w d false)) c) b) a x =
        xor (xor (altMat Q1 d c && altMat Q2 b a) (altMat Q1 d b && altMat Q2 c a))
            (altMat Q1 d a && altMat Q2 c b) := by
      apply deriv3_const1_mul_const2 hab hac hbc
      · intro v _ z; exact evalQuad_secondDeriv Q1 v d z
      · intro u hu v hv z
        have hud : u ≠ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl <;> assumption
        have hvd : v ≠ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption
        have hstep : ∀ w, deriv1 (fun s => evalQuad Q2 (setCoord s d false)) v w =
            deriv1 (evalQuad Q2) v (setCoord w d false) :=
          fun w => deriv1_setCoord_ne (evalQuad Q2) (Ne.symm hvd) false w
        rw [deriv1_congr hstep u z,
            deriv1_setCoord_ne (deriv1 (evalQuad Q2) v) (Ne.symm hud) false z,
            evalQuad_secondDeriv Q2 u v]
    have hterm2 :
        deriv1 (deriv1 (deriv1 (fun w => deriv1 (evalQuad Q2) d w && evalQuad Q1 (setCoord w d true)) c) b) a x =
        xor (xor (altMat Q2 d c && altMat Q1 b a) (altMat Q2 d b && altMat Q1 c a))
            (altMat Q2 d a && altMat Q1 c b) := by
      apply deriv3_const1_mul_const2 hab hac hbc
      · intro v _ z; exact evalQuad_secondDeriv Q2 v d z
      · intro u hu v hv z
        have hud : u ≠ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl <;> assumption
        have hvd : v ≠ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption
        have hstep : ∀ w, deriv1 (fun s => evalQuad Q1 (setCoord s d true)) v w =
            deriv1 (evalQuad Q1) v (setCoord w d true) :=
          fun w => deriv1_setCoord_ne (evalQuad Q1) (Ne.symm hvd) true w
        rw [deriv1_congr hstep u z,
            deriv1_setCoord_ne (deriv1 (evalQuad Q1) v) (Ne.symm hud) true z,
            evalQuad_secondDeriv Q1 u v]
    rw [hterm1, hterm2]
    unfold wedge4
    rw [altMat_symm Q1 d c, altMat_symm Q1 d b, altMat_symm Q1 d a,
        altMat_symm Q1 b a, altMat_symm Q1 c a, altMat_symm Q1 c b,
        altMat_symm Q2 d c, altMat_symm Q2 d b, altMat_symm Q2 d a,
        altMat_symm Q2 b a, altMat_symm Q2 c a, altMat_symm Q2 c b,
        bool_and_comm (altMat Q2 c d) (altMat Q1 a b),
        bool_and_comm (altMat Q2 b d) (altMat Q1 a c),
        bool_and_comm (altMat Q2 a d) (altMat Q1 b c)]
    generalize (altMat Q1 a b && altMat Q2 c d) = t1
    generalize (altMat Q1 a c && altMat Q2 b d) = t2
    generalize (altMat Q1 a d && altMat Q2 b c) = t3
    generalize (altMat Q1 c d && altMat Q2 a b) = t4
    generalize (altMat Q1 b d && altMat Q2 a c) = t5
    generalize (altMat Q1 b c && altMat Q2 a d) = t6
    cases t1 <;> cases t2 <;> cases t3 <;> cases t4 <;> cases t5 <;> cases t6 <;> rfl
  · have hdup : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
      unfold PairwiseDistinct at hpd
      by_cases h1 : a = b
      · exact Or.inl h1
      · by_cases h2 : a = c
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : a = d
          · exact Or.inr (Or.inr (Or.inl h3))
          · by_cases h4 : b = c
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            · by_cases h5 : b = d
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
              · by_cases h6 : c = d
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
                · exact absurd ⟨h1, h2, h3, h4, h5, h6⟩ hpd
    rw [wedge4_eq_false_of_dup (altMat_diag Q1) (altMat_symm Q1)
          (altMat_diag Q2) (altMat_symm Q2) hdup]
    let f := fun z => evalQuad Q1 z && evalQuad Q2 z
    change deriv1 (deriv1 (deriv1 (deriv1 f d) c) b) a x = false
    rcases hdup with h | h | h | h | h | h
    · subst h; exact deriv1_self_zero _ a x
    · subst h
      rw [deriv1_congr (fun z => deriv1_comm (deriv1 f d) a b z) a x, deriv1_self_zero]
    · subst h
      have h1 : ∀ z, deriv1 (deriv1 f a) c z = deriv1 (deriv1 f c) a z :=
        fun z => deriv1_comm f a c z
      have h2 : ∀ z, deriv1 (deriv1 (deriv1 f a) c) b z = deriv1 (deriv1 (deriv1 f c) b) a z :=
        fun z => by rw [deriv1_congr h1 b z, deriv1_comm]
      rw [deriv1_congr h2 a x, deriv1_self_zero]
    · subst h
      rw [deriv1_congr (fun z => deriv1_self_zero (deriv1 f d) b z) a x, deriv1_const]
    · subst h
      have h1 : ∀ z, deriv1 (deriv1 f b) c z = deriv1 (deriv1 f c) b z :=
        fun z => deriv1_comm f b c z
      have h2 : ∀ z, deriv1 (deriv1 (deriv1 f b) c) b z = false :=
        fun z => by rw [deriv1_congr h1 b z, deriv1_self_zero]
      rw [deriv1_congr h2 a x, deriv1_const]
    · subst h
      have h1 : ∀ z, deriv1 (deriv1 f c) c z = false := fun z => deriv1_self_zero f c z
      have h2 : ∀ z, deriv1 (deriv1 (deriv1 f c) c) b z = false :=
        fun z => by rw [deriv1_congr h1 b z, deriv1_const]
      rw [deriv1_congr h2 a x, deriv1_const]

/-! ## Section 3: Universal Dickson Exterior Wedge Kernel Classification -/

/-- Canonical symplectic alternating 2-form `ω_1^(r) = ⨁_{t < r} e_{2t} ∧ e_{2t+1}` on `Fin n`. -/
def dicksonAlt (n r : Nat) : F2Matrix n n :=
  fun i j =>
    decide (i.val < 2 * r ∧ j.val < 2 * r ∧
      ((i.val % 2 = 0 ∧ j.val = i.val + 1) ∨ (j.val % 2 = 0 ∧ i.val = j.val + 1)))

/-- Explicit `QuadPoly n` realizing `evalDickson n r hasTail c`. -/
def dicksonQuadPoly (n r : Nat) (hasTail c : Bool) : QuadPoly n where
  const := c
  lin := fun i => decide (hasTail = true ∧ i.val = 2 * r)
  quad := fun i j => decide (i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1)

theorem altMat_dicksonQuadPoly {n r : Nat} (hasTail c : Bool) :
    altMat (dicksonQuadPoly n r hasTail c) = dicksonAlt n r := by
  funext i j
  unfold altMat dicksonQuadPoly dicksonAlt
  dsimp only
  by_cases h1 : i.val < j.val
  · simp only [h1, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hev, hjeq⟩; exact ⟨hi, by omega, Or.inl ⟨hev, hjeq⟩⟩
    · rintro ⟨hi, _, ⟨hev, hjeq⟩ | ⟨_, hieq⟩⟩
      · exact ⟨hi, hev, hjeq⟩
      · omega
  · by_cases h2 : j.val < i.val
    · simp only [h1, h2, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨hj, hev, hieq⟩; exact ⟨by omega, hj, Or.inr ⟨hev, hieq⟩⟩
      · rintro ⟨_, hj, ⟨_, hjeq⟩ | ⟨hev, hieq⟩⟩
        · omega
        · exact ⟨hj, hev, hieq⟩
    · simp only [h1, h2, ↓reduceIte]
      symm
      apply decide_eq_false
      omega

theorem evalQuad_dicksonQuadPoly {n r : Nat} (h2r : 2 * r ≤ n) (hasTail c : Bool)
    (x : BitString n) :
    evalQuad (dicksonQuadPoly n r hasTail c) x = evalDickson n r hasTail c x := by
  unfold evalQuad dicksonQuadPoly evalDickson
  dsimp only
  have hlin : xorSum n (fun i => decide (hasTail = true ∧ i.val = 2 * r) && x i) =
      (if h : hasTail = true ∧ 2 * r < n then x ⟨2 * r, h.2⟩ else false) := by
    by_cases ht : hasTail = true ∧ 2 * r < n
    · rw [dif_pos ht]
      let p : Fin n := ⟨2 * r, ht.2⟩
      have hc : xorSum n (fun i => decide (hasTail = true ∧ i.val = 2 * r) && x i) =
          xorSum n (fun i => decide (i = p) && x i) := by
        apply xorSum_congr; intro i
        by_cases hi : i = p
        · subst hi; simp [p, ht.1]
        · have hv : i.val ≠ 2 * r := fun e => hi (Fin.ext e)
          simp [hi, hv]
      rw [hc, xorSum_decide_eq p x]
    · rw [dif_neg ht]
      refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
      intro i
      have hnot : ¬ (hasTail = true ∧ i.val = 2 * r) := by
        rintro ⟨h1, h2⟩; exact ht ⟨h1, by have := i.isLt; omega⟩
      simp [hnot]
  have hquad :
      xorSum n (fun i => xorSum n (fun j =>
        if i.val < j.val then
          decide (i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) && (x i && x j)
        else false)) =
      xorSum r (fun t =>
        if h : 2 * t.val + 1 < n then x ⟨2 * t.val, by omega⟩ && x ⟨2 * t.val + 1, h⟩
        else false) := by
    have hinner : ∀ i : Fin n,
        xorSum n (fun j =>
          if i.val < j.val then
            decide (i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) && (x i && x j)
          else false) =
        if h : i.val < 2 * r ∧ i.val % 2 = 0 then
          x i && x ⟨i.val + 1, by omega⟩
        else false := by
      intro i
      by_cases hi : i.val < 2 * r ∧ i.val % 2 = 0
      · rw [dif_pos hi]
        let p : Fin n := ⟨i.val + 1, by omega⟩
        have hc : xorSum n (fun j =>
            if i.val < j.val then
              decide (i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) && (x i && x j)
            else false) =
            xorSum n (fun j => if j = p then x i && x p else false) := by
          apply xorSum_congr; intro j
          by_cases hj : j = p
          · subst hj; simp [p, hi.1, hi.2]
          · have hv : j.val ≠ i.val + 1 := fun e => hj (Fin.ext e)
            by_cases hlt : i.val < j.val <;> simp [hj, hv, hlt]
        rw [hc, xorSum_single_true p]
      · rw [dif_neg hi]
        refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
        intro j
        have hnot : ¬ (i.val < 2 * r ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) :=
          fun h => hi ⟨h.1, h.2.1⟩
        by_cases hlt : i.val < j.val <;> simp [hlt, hnot]
    rw [xorSum_congr hinner]
    rw [xorSum_eq_prefix h2r]
    · clear hinner hlin
      have hpair : ∀ (k : Nat) (hk : 2 * k ≤ n),
          xorSum (2 * k) (fun i =>
            if h : i.val < 2 * k ∧ i.val % 2 = 0 then
              x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ && x ⟨i.val + 1, by omega⟩
            else false) =
          xorSum k (fun t =>
            if h : 2 * t.val + 1 < n then x ⟨2 * t.val, by omega⟩ && x ⟨2 * t.val + 1, h⟩
            else false) := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          change xor (xor (xorSum (2 * k) (fun i =>
              if h : i.val < 2 * (k + 1) ∧ i.val % 2 = 0 then
                x ⟨i.val, by omega⟩ && x ⟨i.val + 1, by omega⟩
              else false))
              (if h : 2 * k < 2 * (k + 1) ∧ (2 * k) % 2 = 0 then
                x ⟨2 * k, by omega⟩ && x ⟨2 * k + 1, by omega⟩
              else false))
              (if h : 2 * k + 1 < 2 * (k + 1) ∧ (2 * k + 1) % 2 = 0 then
                x ⟨2 * k + 1, by omega⟩ && x ⟨2 * k + 1 + 1, by omega⟩
              else false) =
              xor (xorSum k (fun t =>
                if h : 2 * t.val + 1 < n then x ⟨2 * t.val, by omega⟩ && x ⟨2 * t.val + 1, h⟩
                else false))
                (if h : 2 * k + 1 < n then x ⟨2 * k, by omega⟩ && x ⟨2 * k + 1, h⟩ else false)
          have hodd : ¬ (2 * k + 1 < 2 * (k + 1) ∧ (2 * k + 1) % 2 = 0) := by omega
          have heven : 2 * k < 2 * (k + 1) ∧ (2 * k) % 2 = 0 := by omega
          have hlt : 2 * k + 1 < n := by omega
          rw [dif_neg hodd, dif_pos heven, dif_pos hlt, bool_xor_false]
          congr 1
          rw [← ih (by omega)]
          apply xorSum_congr; intro i
          have hilt : i.val < 2 * k := i.isLt
          have hilt2 : i.val < 2 * (k + 1) := by omega
          by_cases hev : i.val % 2 = 0 <;> simp [hilt, hilt2, hev]
      exact hpair r h2r
    · intro j hge
      have hnot : ¬ (j.val < 2 * r ∧ j.val % 2 = 0) := by omega
      simp [hnot]
  rw [hlin, hquad, bool_xor_comm]
  generalize (if h : hasTail = true ∧ 2 * r < n then x ⟨2 * r, h.2⟩ else false) = T
  generalize xorSum r (fun t =>
      if h : 2 * t.val + 1 < n then x ⟨2 * t.val, by omega⟩ && x ⟨2 * t.val + 1, h⟩
      else false) = S
  cases c <;> cases T <;> cases S <;> rfl

/-- Master 4-tuple pairing identity for `dicksonAlt n r` on any symplectic pair `(2s, 2s+1)`. -/
theorem wedge4_dickson_pair {n r s : Nat} (h2r : 2 * r ≤ n) (hs : s < r)
    (B : F2Matrix n n) (c d : Fin n)
    (hc0 : c.val ≠ 2 * s) (hc1 : c.val ≠ 2 * s + 1)
    (hd0 : d.val ≠ 2 * s) (hd1 : d.val ≠ 2 * s + 1) :
    wedge4 (dicksonAlt n r) B ⟨2 * s, by omega⟩ ⟨2 * s + 1, by omega⟩ c d =
      xor (B c d) (dicksonAlt n r c d && B ⟨2 * s, by omega⟩ ⟨2 * s + 1, by omega⟩) := by
  unfold wedge4
  have hab : dicksonAlt n r ⟨2 * s, by omega⟩ ⟨2 * s + 1, by omega⟩ = true := by
    unfold dicksonAlt
    exact decide_eq_true ⟨by dsimp only; omega, by dsimp only; omega,
      Or.inl ⟨by dsimp only; omega, rfl⟩⟩
  have hac : dicksonAlt n r ⟨2 * s, by omega⟩ c = false := by
    unfold dicksonAlt; simp only [decide_eq_false_iff_not]; omega
  have had : dicksonAlt n r ⟨2 * s, by omega⟩ d = false := by
    unfold dicksonAlt; simp only [decide_eq_false_iff_not]; omega
  have hbc : dicksonAlt n r ⟨2 * s + 1, by omega⟩ c = false := by
    unfold dicksonAlt; simp only [decide_eq_false_iff_not]; omega
  have hbd : dicksonAlt n r ⟨2 * s + 1, by omega⟩ d = false := by
    unfold dicksonAlt; simp only [decide_eq_false_iff_not]; omega
  rw [hab, hac, had, hbc, hbd]
  simp only [bool_true_and, bool_false_and, bool_xor_false, bool_false_xor]

/-- Universal All-`n` Exterior Wedge Kernel Rigidity at Symplectic Rank `≥ 6` (`r ≥ 3`):
    `ker(ω_1^(r) ∧ ·) = {0, ω_1^(r)}`. -/
theorem dickson_wedge_kernel_rank_ge_6 {n r : Nat} (hr : 3 ≤ r) (h2r : 2 * r ≤ n)
    (B : F2Matrix n n) (hdiag : ∀ i : Fin n, B i i = false)
    (hsymm : ∀ i j : Fin n, B i j = B j i)
    (hwedge : ∀ a b c d : Fin n, PairwiseDistinct a b c d →
      wedge4 (dicksonAlt n r) B a b c d = false) :
    ∀ i j : Fin n, B i j = (B ⟨0, by omega⟩ ⟨1, by omega⟩ && dicksonAlt n r i j) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    have hd : dicksonAlt n r i i = false := by
      unfold dicksonAlt; simp only [decide_eq_false_iff_not]; omega
    rw [hdiag i, hd, bool_and_false]
  · cases hda : dicksonAlt n r i j
    · rw [bool_and_false]
      let s : Nat :=
        if i.val / 2 ≠ 0 ∧ j.val / 2 ≠ 0 then 0
        else if i.val / 2 ≠ 1 ∧ j.val / 2 ≠ 1 then 1
        else 2
      have hs : s < r := by
        dsimp only [s]
        split
        · omega
        · split <;> omega
      have hne : i.val ≠ 2 * s ∧ i.val ≠ 2 * s + 1 ∧ j.val ≠ 2 * s ∧ j.val ≠ 2 * s + 1 := by
        dsimp only [s]
        split
        · omega
        · split <;> omega
      have hpd : PairwiseDistinct (⟨2 * s, by omega⟩ : Fin n) ⟨2 * s + 1, by omega⟩ i j := by
        refine ⟨?_, ?_, ?_, ?_, ?_, hij⟩ <;> intro e <;> have hv := congrArg Fin.val e <;>
          dsimp only at hv <;> omega
      have hw := hwedge ⟨2 * s, by omega⟩ ⟨2 * s + 1, by omega⟩ i j hpd
      rw [wedge4_dickson_pair h2r hs B i j hne.1 hne.2.1 hne.2.2.1 hne.2.2.2,
          hda, bool_false_and, bool_xor_false] at hw
      exact hw
    · rw [bool_and_true]
      unfold dicksonAlt at hda
      rw [decide_eq_true_eq] at hda
      by_cases hi0 : i.val = 0
      · have hj1 : j.val = 1 := by omega
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hj' : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [hi', hj']
      · by_cases hi1 : i.val = 1
        · have hj0 : j.val = 0 := by omega
          have hi' : i = ⟨1, by omega⟩ := Fin.ext hi1
          have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hi', hj', hsymm]
        · have hne : i.val ≠ 0 ∧ i.val ≠ 1 ∧ j.val ≠ 0 ∧ j.val ≠ 1 := by omega
          have hpd : PairwiseDistinct (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ i j := by
            refine ⟨?_, ?_, ?_, ?_, ?_, hij⟩ <;> intro e <;> have hv := congrArg Fin.val e <;>
              dsimp only at hv <;> omega
          have hw := hwedge ⟨0, by omega⟩ ⟨1, by omega⟩ i j hpd
          have hpair := wedge4_dickson_pair (s := 0) h2r (by omega) B i j
            hne.1 hne.2.1 hne.2.2.1 hne.2.2.2
          have hd_true : dicksonAlt n r i j = true := by
            unfold dicksonAlt; simp only [decide_eq_true_eq]; exact hda
          rw [hpair, hd_true, bool_true_and] at hw
          cases hb1 : B i j <;> cases hb2 : B ⟨0, by omega⟩ ⟨1, by omega⟩ <;>
            simp [hb1, hb2] at hw ⊢

/-- Universal All-`n` Exterior Wedge Kernel Classification at Symplectic Rank `4` (`r = 2`):
    support is strictly localized inside `V_4 = {0, 1, 2, 3}` with `B 0 1 = B 2 3`. -/
theorem dickson_wedge_kernel_rank_4 {n : Nat} (hn : 4 ≤ n)
    (B : F2Matrix n n) (hdiag : ∀ i : Fin n, B i i = false)
    (_hsymm : ∀ i j : Fin n, B i j = B j i)
    (hwedge : ∀ a b c d : Fin n, PairwiseDistinct a b c d →
      wedge4 (dicksonAlt n 2) B a b c d = false) :
    (∀ i j : Fin n, (4 ≤ i.val ∨ 4 ≤ j.val) → B i j = false) ∧
    B ⟨0, by omega⟩ ⟨1, by omega⟩ = B ⟨2, by omega⟩ ⟨3, by omega⟩ := by
  constructor
  · intro i j hge
    by_cases hij : i = j
    · subst hij; exact hdiag i
    · let s : Nat := if i.val / 2 ≠ 0 ∧ j.val / 2 ≠ 0 then 0 else 1
      have hs : s < 2 := by dsimp only [s]; split <;> omega
      have hne : i.val ≠ 2 * s ∧ i.val ≠ 2 * s + 1 ∧ j.val ≠ 2 * s ∧ j.val ≠ 2 * s + 1 := by
        dsimp only [s]; split <;> omega
      have hpd : PairwiseDistinct (⟨2 * s, by omega⟩ : Fin n) ⟨2 * s + 1, by omega⟩ i j := by
        refine ⟨?_, ?_, ?_, ?_, ?_, hij⟩ <;> intro e <;> have hv := congrArg Fin.val e <;>
          dsimp only at hv <;> omega
      have hda : dicksonAlt n 2 i j = false := by
        unfold dicksonAlt; simp only [decide_eq_false_iff_not]; omega
      have hw := hwedge ⟨2 * s, by omega⟩ ⟨2 * s + 1, by omega⟩ i j hpd
      rw [wedge4_dickson_pair (show 2 * 2 ≤ n by omega) hs B i j
            hne.1 hne.2.1 hne.2.2.1 hne.2.2.2,
          hda, bool_false_and, bool_xor_false] at hw
      exact hw
  · have hpd : PairwiseDistinct (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> have hv := congrArg Fin.val e <;>
        dsimp only at hv <;> omega
    have hw := hwedge ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ hpd
    have hpair := wedge4_dickson_pair (r := 2) (s := 0) (by omega) (by omega) B
      ⟨2, by omega⟩ ⟨3, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)
    have h23 : dicksonAlt n 2 ⟨2, by omega⟩ ⟨3, by omega⟩ = true := by
      unfold dicksonAlt
      simp
    rw [hpair, h23, bool_true_and] at hw
    cases hb1 : B ⟨0, by omega⟩ ⟨1, by omega⟩ <;>
      cases hb2 : B ⟨2, by omega⟩ ⟨3, by omega⟩ <;>
      simp [hb1, hb2] at hw ⊢

/-! ## Section 4: Universal All-`n` Rank-6 Cubic Product Collapse -/

theorem hasF2Factor_mono {m n k k' : Nat} {M : F2Matrix m n}
    (hfac : HasF2Factor M k) (hle : k ≤ k') : HasF2Factor M k' := by
  obtain ⟨U, V, hUV⟩ := hfac
  refine ⟨fun i t => if h : t.val < k then U i ⟨t.val, h⟩ else false,
          fun t j => if h : t.val < k then V ⟨t.val, h⟩ j else false, fun i j => ?_⟩
  rw [xorSum_eq_prefix hle]
  · rw [hUV i j]
    apply xorSum_congr; intro t
    simp [t.isLt]
  · intro t hge
    have hnot : ¬ (t.val < k) := by omega
    simp [hnot]

theorem hasF2Factor_dicksonAlt {n r : Nat} (h2r : 2 * r ≤ n) :
    HasF2Factor (dicksonAlt n r) (2 * r) := by
  let U : F2Matrix n (2 * r) := fun i t => decide (i.val = t.val)
  let V : F2Matrix (2 * r) n := fun t j => dicksonAlt n r ⟨t.val, by omega⟩ j
  refine ⟨U, V, fun i j => ?_⟩
  by_cases hi : i.val < 2 * r
  · let ti : Fin (2 * r) := ⟨i.val, hi⟩
    have hc : xorSum (2 * r) (fun t => U i t && V t j) =
        xorSum (2 * r) (fun t => decide (t = ti) && V t j) := by
      apply xorSum_congr; intro t
      dsimp only [U]
      by_cases ht : t = ti
      · subst ht; simp [ti]
      · have hne : i.val ≠ t.val := fun e => ht (Fin.ext e.symm)
        simp [ht, hne]
    rw [hc, xorSum_decide_eq ti (fun t => V t j)]
  · have hd0 : dicksonAlt n r i j = false := by
      unfold dicksonAlt; simp only [decide_eq_false_iff_not]; omega
    rw [hd0]
    symm
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero (2 * r))
    intro t
    dsimp only [U]
    have hne : i.val ≠ t.val := by have := t.isLt; omega
    simp [hne]

/-- Exact bilinear polarization of a `QuadPoly n` via iterated directional derivatives. -/
theorem dirDeriv2_evalQuad {n : Nat} (Q : QuadPoly n) (u v x : BitString n) :
    dirDeriv (dirDeriv (evalQuad Q) v) u x =
      xorSum n (fun i => xorSum n (fun j => altMat Q i j && (v i && u j))) := by
  have hunit_u : ∀ (i : Fin n) (z : BitString n),
      dirDeriv (deriv1 (evalQuad Q) i) u z = xorSum n (fun j => altMat Q i j && u j) := by
    intro i z
    have haff : ∀ w, deriv1 (evalQuad Q) i w = xor (Q.lin i) (xorSum n (fun j => altMat Q i j && w j)) :=
      fun w => evalQuad_partialDeriv Q i w
    rw [dirDeriv_congr haff u z]
    unfold dirDeriv xorVec
    dsimp only
    rw [dotProd_xor_right]
    generalize Q.lin i = c
    generalize xorSum n (fun j => altMat Q i j && z j) = A
    generalize xorSum n (fun j => altMat Q i j && u j) = B
    cases c <;> cases A <;> cases B <;> rfl
  have hpref : ∀ (k : Nat) (hk : k ≤ n) (z : BitString n),
      dirDeriv (dirDeriv (evalQuad Q) (truncBits v k)) u z =
      xorSum k (fun i => xorSum n (fun j =>
        altMat Q ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ j &&
          (v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ && u j))) := by
    intro k
    induction k with
    | zero =>
      intro _ z
      rw [truncBits_zero]
      have h0 : ∀ w, dirDeriv (evalQuad Q) (zeroBit n) w = false := fun w => dirDeriv_zero _ w
      rw [dirDeriv_congr h0 u z, dirDeriv_const]; rfl
    | succ k ih =>
      intro hk z
      have hstep : ∀ w, dirDeriv (evalQuad Q) (truncBits v (k + 1)) w =
          xor (dirDeriv (evalQuad Q) (if v ⟨k, hk⟩ then unitBit ⟨k, hk⟩ else zeroBit n)
                (xorVec w (truncBits v k)))
              (dirDeriv (evalQuad Q) (truncBits v k) w) := fun w => by
        rw [truncBits_succ v hk, dirDeriv_xorVec]
      rw [dirDeriv_congr hstep u z, dirDeriv_xor]
      have htrans : dirDeriv (fun w => dirDeriv (evalQuad Q)
            (if v ⟨k, hk⟩ then unitBit ⟨k, hk⟩ else zeroBit n) (xorVec w (truncBits v k))) u z =
          dirDeriv (dirDeriv (evalQuad Q) (if v ⟨k, hk⟩ then unitBit ⟨k, hk⟩ else zeroBit n))
            u (xorVec z (truncBits v k)) := by
        unfold dirDeriv; dsimp only
        have hx1 : xorVec (xorVec z u) (truncBits v k) = xorVec (xorVec z (truncBits v k)) u := by
          rw [xorVec_assoc, xorVec_comm u (truncBits v k), ← xorVec_assoc]
        rw [hx1]
      rw [htrans, ih (Nat.le_of_succ_le hk) z]
      change xor _ (xorSum k _) = xor (xorSum k _) _
      rw [bool_xor_comm]
      congr 1
      cases hv : v ⟨k, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h0 : ∀ w, dirDeriv (evalQuad Q) (zeroBit n) w = false := fun w => dirDeriv_zero _ w
        rw [dirDeriv_congr h0 u _, dirDeriv_const]
        symm
        refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
        intro j; simp [hv]
      · simp only [↓reduceIte]
        have h1 : ∀ w, dirDeriv (evalQuad Q) (unitBit ⟨k, hk⟩) w = deriv1 (evalQuad Q) ⟨k, hk⟩ w :=
          fun w => dirDeriv_unitBit _ _ w
        rw [dirDeriv_congr h1 u _, hunit_u ⟨k, hk⟩]
        apply xorSum_congr; intro j; simp [hv]
  have hfull := hpref n (Nat.le_refl n) x
  rw [truncBits_full v] at hfull
  exact hfull

/-- Congruence invariance of `HasF2Factor (altMat ·) k` under `F2AffineEquiv`. -/
theorem hasF2Factor_altMat_of_affineEquiv {n k : Nat} (Q1 Q2 : QuadPoly n)
    (T : F2AffineEquiv n) (heq : ∀ y, evalQuad Q1 y = evalQuad Q2 (T.toFun y))
    (hfac : HasF2Factor (altMat Q2) k) : HasF2Factor (altMat Q1) k := by
  let M : F2Matrix n n := T.toAffineMap.M
  have halt : ∀ a b : Fin n,
      altMat Q1 a b = xorSum n (fun i => xorSum n (fun j => altMat Q2 i j && (M i a && M j b))) := by
    intro a b
    have h2 : deriv1 (deriv1 (evalQuad Q1) a) b (zeroBit n) = altMat Q1 a b :=
      evalQuad_secondDeriv Q1 b a (zeroBit n)
    rw [← h2, ← dirDeriv_unitBit,
        dirDeriv_congr (fun z => (dirDeriv_unitBit (evalQuad Q1) a z).symm) (unitBit b)]
    have hcomp : ∀ z, evalQuad Q1 z = evalQuad Q2 (evalAffine T.toAffineMap z) :=
      fun z => by rw [← T.toFun_eq_evalAffine z]; exact heq z
    have hd1 : ∀ z, dirDeriv (evalQuad Q1) (unitBit a) z =
        dirDeriv (evalQuad Q2) (mulVec M (unitBit a)) (evalAffine T.toAffineMap z) :=
      fun z => by rw [dirDeriv_congr hcomp (unitBit a) z, dirDeriv_comp_affineMap]
    rw [dirDeriv_congr hd1 (unitBit b) (zeroBit n),
        dirDeriv_comp_affineMap T.toAffineMap (dirDeriv (evalQuad Q2) (mulVec M (unitBit a))),
        dirDeriv2_evalQuad]
    have hcol : ∀ (c i : Fin n), mulVec M (unitBit c) i = M i c := by
      intro c i
      unfold mulVec unitBit
      have hc : xorSum n (fun t => M i t && decide (t = c)) =
          xorSum n (fun t => decide (t = c) && M i t) := by
        apply xorSum_congr; intro t; exact bool_and_comm _ _
      rw [hc, xorSum_decide_eq c (M i)]
    apply xorSum_congr; intro i
    apply xorSum_congr; intro j
    rw [hcol a i, hcol b j]
  obtain ⟨U, V, hUV⟩ := hfac
  refine ⟨fun a t => xorSum n (fun i => M i a && U i t),
          fun t b => xorSum n (fun j => V t j && M j b), fun a b => ?_⟩
  rw [halt a b]
  have h1 : xorSum n (fun i => xorSum n (fun j => altMat Q2 i j && (M i a && M j b))) =
      xorSum n (fun i => xorSum n (fun j =>
        xorSum k (fun t => (M i a && U i t) && (V t j && M j b)))) := by
    apply xorSum_congr; intro i
    apply xorSum_congr; intro j
    rw [hUV i j, ← xorSum_and_right]
    apply xorSum_congr; intro t
    cases U i t <;> cases V t j <;> cases M i a <;> cases M j b <;> rfl
  rw [h1]
  have h2 : xorSum n (fun i => xorSum n (fun j =>
      xorSum k (fun t => (M i a && U i t) && (V t j && M j b)))) =
      xorSum k (fun t => xorSum n (fun i => (M i a && U i t) &&
        xorSum n (fun j => V t j && M j b))) := by
    have ha : ∀ i, xorSum n (fun j => xorSum k (fun t => (M i a && U i t) && (V t j && M j b))) =
        xorSum k (fun t => (M i a && U i t) && xorSum n (fun j => V t j && M j b)) := by
      intro i
      rw [xorSum_swap]
      apply xorSum_congr; intro t
      exact xorSum_and_left n (M i a && U i t) (fun j => V t j && M j b)
    rw [xorSum_congr ha, xorSum_swap]
  rw [h2]
  apply xorSum_congr; intro t
  exact xorSum_and_right n (fun i => M i a && U i t) _

/-- Universal All-`n` Rank-6 Cubic Product Collapse (Theorem 16A.1):
    For every `n : Nat` and `Q1 Q2 : QuadPoly n`, if `evalQuad Q1 && evalQuad Q2` has degree `≤ 3`
    and `altMat Q1` has `F_2`-rank `≥ 6` (`¬ HasF2Factor (altMat Q1) 4`), then there exists an
    affine function `A` such that `(evalQuad Q1 x && evalQuad Q2 x) = (evalQuad Q1 x && A x)`. -/
theorem universal_rank6_cubic_product_collapse {n : Nat} (Q1 Q2 : QuadPoly n)
    (hdeg : IsDegLe3 (fun x => evalQuad Q1 x && evalQuad Q2 x))
    (hrk : ¬ HasF2Factor (altMat Q1) 4) :
    ∃ A : BitString n → Bool, IsAffine A ∧
      ∀ x : BitString n, (evalQuad Q1 x && evalQuad Q2 x) = (evalQuad Q1 x && A x) := by
  obtain ⟨T, r, hasTail, cD, h2r, _, hDick⟩ := dickson_normal_form_universal n Q1
  let QD : QuadPoly n := dicksonQuadPoly n r hasTail cD
  have hQD_eval : ∀ x, evalQuad Q1 (T.toFun x) = evalQuad QD x :=
    fun x => (hDick x).trans (evalQuad_dicksonQuadPoly h2r hasTail cD x).symm
  have hQ1_symm : ∀ y, evalQuad Q1 y = evalQuad QD (T.symm.toFun y) := by
    intro y
    rw [T.symm_toFun, ← hQD_eval (T.invFun y), T.right_inv y]
  have hr3 : 3 ≤ r := by
    apply Nat.le_of_not_lt
    intro hlt
    have h2r4 : 2 * r ≤ 4 := by omega
    have hfacD : HasF2Factor (altMat QD) 4 := by
      rw [altMat_dicksonQuadPoly hasTail cD]
      exact hasF2Factor_mono (hasF2Factor_dicksonAlt h2r) h2r4
    exact hrk (hasF2Factor_altMat_of_affineEquiv Q1 QD T.symm hQ1_symm hfacD)
  obtain ⟨QG, hQG⟩ := isQuad_comp_affineEquiv T ⟨Q2, fun _ => rfl⟩
  dsimp only at hQG
  have hprod_deg : IsDegLe3 (fun x => evalQuad QD x && evalQuad QG x) := by
    refine isDegLe3_congr (fun x => ?_) (isDegLe3_comp_affineEquiv T hdeg)
    dsimp only
    rw [hQD_eval x, hQG x]
  have hwedge : ∀ a b c d : Fin n, PairwiseDistinct a b c d →
      wedge4 (dicksonAlt n r) (altMat QG) a b c d = false := by
    intro a b c d _
    have h4 := hprod_deg a b c d (zeroBit n)
    rw [quad_mul_fourth_deriv_eq_wedge4 QD QG a b c d (zeroBit n),
        altMat_dicksonQuadPoly hasTail cD] at h4
    exact h4
  have hker := dickson_wedge_kernel_rank_ge_6 hr3 h2r (altMat QG)
    (altMat_diag QG) (altMat_symm QG) hwedge
  let γ : Bool := altMat QG ⟨0, by omega⟩ ⟨1, by omega⟩
  let A' : BitString n → Bool := fun x =>
    xor (γ && xor true (evalQuad QD x)) (evalQuad QG x)
  have hA'_aff : IsAffine A' := by
    rw [isAffine_iff_second_deriv_zero]
    intro a b x
    have h1 : ∀ z, deriv1 A' b z = xor (γ && deriv1 (evalQuad QD) b z) (deriv1 (evalQuad QG) b z) := by
      intro z
      dsimp only [A']
      rw [deriv1_xor, deriv1_and_const_left, deriv1_xor, deriv1_const, bool_false_xor]
    rw [deriv1_congr h1 a x, deriv1_xor, deriv1_and_const_left,
        evalQuad_secondDeriv QD a b x, evalQuad_secondDeriv QG a b x,
        altMat_dicksonQuadPoly hasTail cD, hker b a]
    exact bool_xor_self _
  have hA'_eq : ∀ x, (evalQuad QD x && evalQuad QG x) = (evalQuad QD x && A' x) := by
    intro x
    dsimp only [A']
    generalize evalQuad QD x = d
    generalize evalQuad QG x = g
    cases γ <;> cases d <;> cases g <;> rfl
  refine ⟨fun y => A' (T.symm.toFun y), isAffine_comp_affineEquiv T.symm hA'_aff, fun y => ?_⟩
  dsimp only
  rw [hQ1_symm y]
  have hQ2y : evalQuad Q2 y = evalQuad QG (T.symm.toFun y) := by
    rw [T.symm_toFun, ← hQG (T.invFun y), T.right_inv y]
  rw [hQ2y, hA'_eq (T.symm.toFun y)]

/-- `IsQuad` wrapper for `universal_rank6_cubic_product_collapse`. -/
theorem universal_rank6_cubic_product_collapse_isQuad {n : Nat}
    {P1 P2 : BitString n → Bool} (Q1 : QuadPoly n)
    (h1 : ∀ x, P1 x = evalQuad Q1 x) (h2 : IsQuad P2)
    (hdeg : IsDegLe3 (fun x => P1 x && P2 x))
    (hrk : ¬ HasF2Factor (altMat Q1) 4) :
    ∃ A : BitString n → Bool, IsAffine A ∧
      ∀ x : BitString n, (P1 x && P2 x) = (P1 x && A x) := by
  obtain ⟨Q2, hQ2⟩ := h2
  have hdeg' : IsDegLe3 (fun x => evalQuad Q1 x && evalQuad Q2 x) :=
    isDegLe3_congr (fun x => by rw [h1 x, hQ2 x]) hdeg
  obtain ⟨A, hA, hEq⟩ := universal_rank6_cubic_product_collapse Q1 Q2 hdeg' hrk
  refine ⟨A, hA, fun x => ?_⟩
  rw [h1 x, hQ2 x, hEq x]

/-! ## Section 5: Hyperplane Restriction, `HasCubicCodimGe`, Theorem 16B.1, and `mc_ge_cd3_add_two` -/

/-- Canonical dimension-preserving affine projection onto the hyperplane `{x | u · x = b}`
    by eliminating the smallest active coordinate `p = findMinFin n u`. -/
def hyperplaneProjMap {n : Nat} (u : BitString n) (b : Bool) : AffineMap n n :=
  match findMinFin n u with
  | none => { c := fun _ => false, M := fun i j => decide (i = j) }
  | some p => {
      c := fun i => if i = p then b else false
      M := fun i j => if i = p then (if j = p then false else u j) else decide (i = j)
    }

/-- Hyperplane restriction of `f : BitString n → Bool` along `{x | u · x = b}`. -/
def restrictHyperplane {n : Nat} (f : BitString n → Bool) (u : BitString n) (b : Bool) :
    BitString n → Bool :=
  fun x => f (evalAffine (hyperplaneProjMap u b) x)

theorem evalAffine_hyperplaneProjMap_ne {n : Nat} (u : BitString n) (b : Bool)
    {p : Fin n} (hfind : findMinFin n u = some p) (x : BitString n) {i : Fin n} (hi : i ≠ p) :
    evalAffine (hyperplaneProjMap u b) x i = x i := by
  unfold evalAffine hyperplaneProjMap
  rw [hfind]
  dsimp only
  simp only [hi, ↓reduceIte, bool_false_xor]
  have hc : xorSum n (fun j => decide (i = j) && x j) = xorSum n (fun j => decide (j = i) && x j) := by
    apply xorSum_congr; intro j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  rw [hc, xorSum_decide_eq i x]

theorem evalAffine_hyperplaneProjMap_eq {n : Nat} (u : BitString n) (b : Bool)
    {p : Fin n} (hfind : findMinFin n u = some p) (x : BitString n) :
    evalAffine (hyperplaneProjMap u b) x p =
      xor b (xorSum n (fun j => if j = p then false else u j && x j)) := by
  unfold evalAffine hyperplaneProjMap
  rw [hfind]
  dsimp only
  simp only [↓reduceIte]
  congr 1
  apply xorSum_congr; intro j
  by_cases hj : j = p
  · simp [hj]
  · simp [hj]

theorem hyperplaneProjMap_dot_eq {n : Nat} (u : BitString n) (b : Bool)
    (hu : ∃ i : Fin n, u i = true) (x : BitString n) :
    xorSum n (fun i => u i && evalAffine (hyperplaneProjMap u b) x i) = b := by
  cases hfind : findMinFin n u with
  | none =>
    exfalso
    obtain ⟨i, hi⟩ := hu
    rw [findMinFin_none hfind i] at hi
    cases hi
  | some p =>
    have hp : u p = true := (findMinFin_some hfind).1
    rw [xorSum_split_at p, hp, bool_true_and, evalAffine_hyperplaneProjMap_eq u b hfind x]
    have hrest : xorSum n (fun i => if i = p then false else u i && evalAffine (hyperplaneProjMap u b) x i) =
        xorSum n (fun i => if i = p then false else u i && x i) := by
      apply xorSum_congr; intro i
      by_cases hi : i = p
      · simp [hi]
      · simp [hi, evalAffine_hyperplaneProjMap_ne u b hfind x hi]
    rw [hrest, bool_xor_cancel_right]

theorem hyperplaneProjMap_fix_ker {n : Nat} (u : BitString n) (v : BitString n)
    (hker : xorSum n (fun i => u i && v i) = false) :
    evalAffine (hyperplaneProjMap u false) v = v := by
  cases hfind : findMinFin n u with
  | none =>
    funext i
    unfold evalAffine hyperplaneProjMap
    rw [hfind]
    dsimp only
    rw [bool_false_xor]
    have hc : xorSum n (fun j => decide (i = j) && v j) = xorSum n (fun j => decide (j = i) && v j) := by
      apply xorSum_congr; intro j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]
    rw [hc, xorSum_decide_eq i v]
  | some p =>
    have hp : u p = true := (findMinFin_some hfind).1
    funext i
    by_cases hi : i = p
    · subst hi
      rw [evalAffine_hyperplaneProjMap_eq u false hfind v, bool_false_xor]
      rw [xorSum_split_at i (fun j => u j && v j), hp, bool_true_and] at hker
      generalize v i = vi at hker ⊢
      generalize xorSum n (fun j => if j = i then false else u j && v j) = sv at hker ⊢
      cases vi <;> cases sv <;> simp at hker ⊢
    · exact evalAffine_hyperplaneProjMap_ne u false hfind v hi

theorem hyperplaneProjMap_shift {n : Nat} (u : BitString n) {p : Fin n}
    (hfind : findMinFin n u = some p) (x : BitString n) :
    evalAffine (hyperplaneProjMap u true) x =
      xorVec (evalAffine (hyperplaneProjMap u false) x) (unitBit p) := by
  funext i
  unfold xorVec unitBit
  by_cases hi : i = p
  · subst hi
    rw [evalAffine_hyperplaneProjMap_eq u true hfind x,
        evalAffine_hyperplaneProjMap_eq u false hfind x]
    simp only [decide_true, bool_false_xor, bool_xor_comm]
  · rw [evalAffine_hyperplaneProjMap_ne u true hfind x hi,
        evalAffine_hyperplaneProjMap_ne u false hfind x hi]
    simp [hi]

/-- Shift-invariance of quadratic collapse across parallel hyperplanes `u · x = false` vs `true`
    for any degree-`≤ 3` function `f`. -/
theorem restrictHyperplane_shift_isQuad {n : Nat} {f : BitString n → Bool}
    (hf : IsDegLe3 f) {u : BitString n} (hu : ∃ i : Fin n, u i = true)
    {b0 : Bool} (hquad : IsQuad (restrictHyperplane f u b0)) :
    ∀ b : Bool, IsQuad (restrictHyperplane f u b) := by
  cases hfind : findMinFin n u with
  | none =>
    exfalso
    obtain ⟨i, hi⟩ := hu
    rw [findMinFin_none hfind i] at hi
    cases hi
  | some p =>
    have hdiff_quad : IsQuad (fun x =>
        xor (restrictHyperplane f u true x) (restrictHyperplane f u false x)) := by
      have hdir2 : HasDirDegLe 2 (dirDeriv f (unitBit p)) :=
        ((isDegLe3_iff_hasDirDegLe_3 f).mp hf) (unitBit p)
      have hq_dir : IsQuad (dirDeriv f (unitBit p)) := (isQuad_iff_hasDirDegLe_2 _).mpr hdir2
      have hcomp := isQuad_comp_affineMap (hyperplaneProjMap u false) hq_dir
      obtain ⟨Q, hQ⟩ := hcomp
      refine ⟨Q, fun x => ?_⟩
      dsimp only
      rw [← hQ x]
      unfold restrictHyperplane dirDeriv
      rw [hyperplaneProjMap_shift u hfind x]
    intro b
    cases b0 <;> cases b
    · exact hquad
    · have hx := isQuad_xor hquad hdiff_quad
      obtain ⟨Q, hQ⟩ := hx
      refine ⟨Q, fun x => ?_⟩
      rw [← hQ x]
      dsimp only
      rw [bool_xor_comm (restrictHyperplane f u true x), bool_xor_cancel_left]
    · have hx := isQuad_xor hquad hdiff_quad
      obtain ⟨Q, hQ⟩ := hx
      refine ⟨Q, fun x => ?_⟩
      rw [← hQ x]
      dsimp only
      rw [bool_xor_cancel_left]
    · exact hquad

/-- Inductive cubic-killing codimension predicate: `HasCubicCodimGe f c` means no sequence of
    `< c` affine hyperplane restrictions reduces `f` to a quadratic (`IsQuad`). -/
def HasCubicCodimGe {n : Nat} (f : BitString n → Bool) : Nat → Prop
  | 0 => True
  | 1 => ¬ IsQuad f
  | c + 2 => ¬ IsQuad f ∧
      ∀ (u : BitString n) (b : Bool), (∃ i : Fin n, u i = true) →
        HasCubicCodimGe (restrictHyperplane f u b) (c + 1)

theorem hasCubicCodimGe_mono : ∀ {n c : Nat} {f : BitString n → Bool},
    HasCubicCodimGe f (c + 1) → HasCubicCodimGe f c
  | _, 0, _, _ => trivial
  | _, 1, _, h => h.1
  | _, _ + 2, _, h => ⟨h.1, fun u b hu => hasCubicCodimGe_mono (h.2 u b hu)⟩

/-! ### Exterior 2-forms `wedge2`, 4×4 Determinant Linear Dependence, and Affine-Product Helpers -/

/-- Exterior 2-form `u ∧ v` represented as an alternating `F_2` matrix. -/
def wedge2 {n : Nat} (u v : Fin n → Bool) : F2Matrix n n :=
  fun i j => xor (u i && v j) (v i && u j)

theorem wedge2_xor_right_self {n : Nat} (u v : Fin n → Bool) (k : Bool) :
    wedge2 u (fun i => xor (v i) (k && u i)) = wedge2 u v := by
  funext i j
  unfold wedge2; dsimp only
  generalize u i = ui; generalize u j = uj; generalize v i = vi; generalize v j = vj
  cases k <;> cases ui <;> cases uj <;> cases vi <;> cases vj <;> rfl

theorem wedge2_xor_left_self {n : Nat} (u v : Fin n → Bool) (k : Bool) :
    wedge2 (fun i => xor (u i) (k && v i)) v = wedge2 u v := by
  funext i j
  unfold wedge2; dsimp only
  generalize u i = ui; generalize u j = uj; generalize v i = vi; generalize v j = vj
  cases k <;> cases ui <;> cases uj <;> cases vi <;> cases vj <;> rfl

theorem expand_wedge2_pair (u1 u2 v1 v2 u3 u4 w3 w4 : Bool) :
    (xor (u1 && v2) (v1 && u2) && xor (u3 && w4) (w3 && u4)) =
      xor (xor ((u1 && u3) && (v2 && w4)) ((u1 && u4) && (v2 && w3)))
          (xor ((u2 && u3) && (v1 && w4)) ((u2 && u4) && (v1 && w3))) := by
  revert u1 u2 v1 v2 u3 u4 w3 w4
  decide

theorem xor12_pairs_cancel (ab ac ad ba bc bd ca cb cd da db dc : Bool) :
    xor (xor (xor (xor (xor bd bc) (xor ad ac))
                  (xor (xor cd cb) (xor ad ab)))
             (xor (xor dc db) (xor ac ab)))
        (xor (xor (xor (xor db da) (xor cb ca))
                  (xor (xor dc da) (xor bc ba)))
             (xor (xor cd ca) (xor bd ba))) = false := by
  have h1 : xor (xor (xor bd bc) (xor ad ac)) (xor (xor cd cb) (xor ad ab)) =
      xor (xor (xor bd bc) (xor ac ab)) (xor cd cb) := by
    cases bd <;> cases bc <;> cases ad <;> cases ac <;> cases cd <;> cases cb <;> cases ab <;> rfl
  rw [h1]
  have h2 : xor (xor (xor (xor bd bc) (xor ac ab)) (xor cd cb)) (xor (xor dc db) (xor ac ab)) =
      xor (xor (xor bd bc) (xor cd cb)) (xor dc db) := by
    cases bd <;> cases bc <;> cases ac <;> cases ab <;> cases cd <;> cases cb <;> cases dc <;> cases db <;> rfl
  rw [h2]
  have h3 : xor (xor (xor db da) (xor cb ca)) (xor (xor dc da) (xor bc ba)) =
      xor (xor (xor db dc) (xor cb bc)) (xor ca ba) := by
    cases db <;> cases da <;> cases cb <;> cases ca <;> cases dc <;> cases bc <;> cases ba <;> rfl
  rw [h3]
  have h4 : xor (xor (xor (xor db dc) (xor cb bc)) (xor ca ba)) (xor (xor cd ca) (xor bd ba)) =
      xor (xor (xor db dc) (xor cb bc)) (xor cd bd) := by
    cases db <;> cases dc <;> cases cb <;> cases bc <;> cases ca <;> cases ba <;> cases cd <;> cases bd <;> rfl
  rw [h4]
  cases bd <;> cases bc <;> cases cd <;> cases cb <;> cases dc <;> cases db <;> rfl

theorem wedge4_wedge2_shared {n : Nat} (u v w : Fin n → Bool) (a b c d : Fin n) :
    wedge4 (wedge2 u v) (wedge2 u w) a b c d = false := by
  unfold wedge4 wedge2
  rw [expand_wedge2_pair (u a) (u b) (v a) (v b) (u c) (u d) (w c) (w d),
      expand_wedge2_pair (u a) (u c) (v a) (v c) (u b) (u d) (w b) (w d),
      expand_wedge2_pair (u a) (u d) (v a) (v d) (u b) (u c) (w b) (w c),
      expand_wedge2_pair (u c) (u d) (v c) (v d) (u a) (u b) (w a) (w b),
      expand_wedge2_pair (u b) (u d) (v b) (v d) (u a) (u c) (w a) (w c),
      expand_wedge2_pair (u b) (u c) (v b) (v c) (u a) (u d) (w a) (w d)]
  rw [bool_and_comm (u d) (u a), bool_and_comm (u c) (u a), bool_and_comm (u b) (u a),
      bool_and_comm (u d) (u b), bool_and_comm (u c) (u b), bool_and_comm (u d) (u c)]
  have hrearr : ∀ (x1 x2 x3 x4 x5 x6 : Bool),
      xor (xor (xor x1 x2) (xor x3 x4)) (xor x5 x6) =
      xor (xor (xor x1 x2) x3) (xor (xor x4 x5) x6) := by
    intro x1 x2 x3 x4 x5 x6
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl
  rw [hrearr]
  exact xor12_pairs_cancel
    ((u c && u d) && (v a && w b))
    ((u b && u d) && (v a && w c))
    ((u b && u c) && (v a && w d))
    ((u c && u d) && (v b && w a))
    ((u a && u d) && (v b && w c))
    ((u a && u c) && (v b && w d))
    ((u b && u d) && (v c && w a))
    ((u a && u d) && (v c && w b))
    ((u a && u b) && (v c && w d))
    ((u b && u c) && (v d && w a))
    ((u a && u c) && (v d && w b))
    ((u a && u b) && (v d && w c))

theorem wedge4_wedge2_add_v0_to_v2 {n : Nat} (v0 v1 v2 v3 : Fin n → Bool) (k : Bool)
    (a b c d : Fin n) :
    wedge4 (wedge2 v0 v1) (wedge2 (fun i => xor (v2 i) (k && v0 i)) v3) a b c d =
      wedge4 (wedge2 v0 v1) (wedge2 v2 v3) a b c d := by
  have heq : wedge2 (fun i => xor (v2 i) (k && v0 i)) v3 =
      (fun i j => xor (wedge2 v2 v3 i j) (k && wedge2 v0 v3 i j)) := by
    funext i j; unfold wedge2; dsimp only
    generalize v2 i = a1; generalize v2 j = a2
    generalize v0 i = b1; generalize v0 j = b2
    generalize v3 i = c1; generalize v3 j = c2
    cases k <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  rw [heq, wedge4_xor_right, wedge4_and_const_right, wedge4_wedge2_shared,
      bool_and_false, bool_xor_false]

theorem wedge4_wedge2_add_v0_to_v3 {n : Nat} (v0 v1 v2 v3 : Fin n → Bool) (k : Bool)
    (a b c d : Fin n) :
    wedge4 (wedge2 v0 v1) (wedge2 v2 (fun i => xor (v3 i) (k && v0 i))) a b c d =
      wedge4 (wedge2 v0 v1) (wedge2 v2 v3) a b c d := by
  have hsym : ∀ (u w : Fin n → Bool), wedge2 u w = wedge2 w u := by
    intro u w; funext i j; unfold wedge2; exact bool_xor_comm _ _
  rw [hsym v2 _, wedge4_wedge2_add_v0_to_v2, hsym v3 v2]

theorem wedge4_wedge2_add_v1_to_v2 {n : Nat} (v0 v1 v2 v3 : Fin n → Bool) (k : Bool)
    (a b c d : Fin n) :
    wedge4 (wedge2 v0 v1) (wedge2 (fun i => xor (v2 i) (k && v1 i)) v3) a b c d =
      wedge4 (wedge2 v0 v1) (wedge2 v2 v3) a b c d := by
  have hsym : wedge2 v0 v1 = wedge2 v1 v0 := by
    funext i j; unfold wedge2; exact bool_xor_comm _ _
  rw [hsym, wedge4_wedge2_add_v0_to_v2]

theorem wedge4_wedge2_add_v1_to_v3 {n : Nat} (v0 v1 v2 v3 : Fin n → Bool) (k : Bool)
    (a b c d : Fin n) :
    wedge4 (wedge2 v0 v1) (wedge2 v2 (fun i => xor (v3 i) (k && v1 i))) a b c d =
      wedge4 (wedge2 v0 v1) (wedge2 v2 v3) a b c d := by
  have hsym : wedge2 v0 v1 = wedge2 v1 v0 := by
    funext i j; unfold wedge2; exact bool_xor_comm _ _
  rw [hsym, wedge4_wedge2_add_v0_to_v3]

/-- Constructive 4-step Gaussian elimination: if `wedge4 (v0 ∧ v1) (v2 ∧ v3)` vanishes on all
    4-tuples, then `{v0, v1, v2, v3}` are linearly dependent over `F_2`. -/
theorem det4_zero_implies_linDep {n : Nat} (v0 v1 v2 v3 : Fin n → Bool)
    (h0 : ∀ a b c d : Fin n, wedge4 (wedge2 v0 v1) (wedge2 v2 v3) a b c d = false) :
    ∃ c0 c1 c2 c3 : Bool, (c0 || c1 || c2 || c3) = true ∧
      ∀ i : Fin n,
        xor (xor (c0 && v0 i) (c1 && v1 i)) (xor (c2 && v2 i) (c3 && v3 i)) = false := by
  cases hf0 : findFin n v0 with
  | none =>
    refine ⟨true, false, false, false, rfl, fun i => ?_⟩
    simp [findFin_none hf0 i]
  | some a =>
    have ha : v0 a = true := findFin_some hf0
    let k1 := v1 a
    let k2 := v2 a
    let k3 := v3 a
    let v1' : Fin n → Bool := fun i => xor (v1 i) (k1 && v0 i)
    let v2' : Fin n → Bool := fun i => xor (v2 i) (k2 && v0 i)
    let v3' : Fin n → Bool := fun i => xor (v3 i) (k3 && v0 i)
    have hv1'a : v1' a = false := by dsimp [v1', k1]; rw [ha, bool_and_true, bool_xor_self]
    have hv2'a : v2' a = false := by dsimp [v2', k2]; rw [ha, bool_and_true, bool_xor_self]
    have hv3'a : v3' a = false := by dsimp [v3', k3]; rw [ha, bool_and_true, bool_xor_self]
    have h1 : ∀ p q r s, wedge4 (wedge2 v0 v1') (wedge2 v2' v3') p q r s = false := by
      intro p q r s
      dsimp only [v1', v2', v3']
      rw [wedge2_xor_right_self, wedge4_wedge2_add_v0_to_v2, wedge4_wedge2_add_v0_to_v3]
      exact h0 p q r s
    cases hf1 : findFin n v1' with
    | none =>
      refine ⟨k1, true, false, false, by cases k1 <;> rfl, fun i => ?_⟩
      have hi := findFin_none hf1 i
      dsimp only [v1'] at hi
      rw [bool_false_and, bool_false_and, bool_xor_false, bool_xor_false, bool_true_and, bool_xor_comm]
      exact hi
    | some b =>
      have hb : v1' b = true := findFin_some hf1
      let m2 := v2' b
      let m3 := v3' b
      let v2'' : Fin n → Bool := fun i => xor (v2' i) (m2 && v1' i)
      let v3'' : Fin n → Bool := fun i => xor (v3' i) (m3 && v1' i)
      have hv2''a : v2'' a = false := by dsimp [v2'']; rw [hv2'a, hv1'a]; simp
      have hv3''a : v3'' a = false := by dsimp [v3'']; rw [hv3'a, hv1'a]; simp
      have hv2''b : v2'' b = false := by dsimp [v2'', m2]; rw [hb, bool_and_true, bool_xor_self]
      have hv3''b : v3'' b = false := by dsimp [v3'', m3]; rw [hb, bool_and_true, bool_xor_self]
      have h2 : ∀ p q r s, wedge4 (wedge2 v0 v1') (wedge2 v2'' v3'') p q r s = false := by
        intro p q r s
        dsimp only [v2'', v3'']
        rw [wedge4_wedge2_add_v1_to_v2, wedge4_wedge2_add_v1_to_v3]
        exact h1 p q r s
      cases hf2 : findFin n v2'' with
      | none =>
        refine ⟨xor k2 (m2 && k1), m2, true, false, by cases k2 <;> cases m2 <;> cases k1 <;> rfl, fun i => ?_⟩
        have hi := findFin_none hf2 i
        dsimp only [v2'', v2', v1'] at hi
        have hlin2 : ∀ (x0 x1 x2 b1 b2 b3 : Bool),
            xor (xor x2 (b2 && x0)) (b3 && xor x1 (b1 && x0)) = false →
            xor (xor (xor b2 (b3 && b1) && x0) (b3 && x1)) (xor (true && x2) (false && v3 i)) = false := by
          intro x0 x1 x2 b1 b2 b3 h
          cases x0 <;> cases x1 <;> cases x2 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at h ⊢
        exact hlin2 (v0 i) (v1 i) (v2 i) k1 k2 m2 hi
      | some c =>
        have hc : v2'' c = true := findFin_some hf2
        let p3 := v3'' c
        let v3''' : Fin n → Bool := fun i => xor (v3'' i) (p3 && v2'' i)
        have hv3'''a : v3''' a = false := by dsimp [v3''']; rw [hv3''a, hv2''a]; simp
        have hv3'''b : v3''' b = false := by dsimp [v3''']; rw [hv3''b, hv2''b]; simp
        have hv3'''c : v3''' c = false := by dsimp [v3''', p3]; rw [hc, bool_and_true, bool_xor_self]
        have h3 : ∀ p q r s, wedge4 (wedge2 v0 v1') (wedge2 v2'' v3''') p q r s = false := by
          intro p q r s
          dsimp only [v3''']
          rw [wedge2_xor_right_self v2'' v3'' p3]
          exact h2 p q r s
        cases hf3 : findFin n v3''' with
        | none =>
          let c0 := xor (xor k3 (m3 && k1)) (p3 && xor k2 (m2 && k1))
          let c1 := xor m3 (p3 && m2)
          refine ⟨c0, c1, p3, true, by cases c0 <;> cases c1 <;> cases p3 <;> rfl, fun i => ?_⟩
          have hi := findFin_none hf3 i
          dsimp only [c0, c1, v3''', v3'', v2'', v3', v2', v1'] at hi ⊢
          have hlin : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 : Bool),
              xor (xor (xor a3 (b0 && a0)) (b1 && xor a1 (b2 && a0)))
                  (b3 && xor (xor a2 (b4 && a0)) (b5 && xor a1 (b2 && a0))) = false →
              xor (xor (xor (xor b0 (b1 && b2)) (b3 && xor b4 (b5 && b2)) && a0)
                       (xor b1 (b3 && b5) && a1))
                  (xor (b3 && a2) (true && a3)) = false := by
            intro a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 h
            cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
              cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
              cases b4 <;> cases b5 <;> simp at h ⊢
          exact hlin (v0 i) (v1 i) (v2 i) (v3 i) k3 m3 k1 p3 k2 m2 hi
        | some d =>
          exfalso
          have hd : v3''' d = true := findFin_some hf3
          have heval := h3 a b c d
          unfold wedge4 wedge2 at heval
          rw [ha, hb, hc, hd, hv1'a, hv2''a, hv2''b, hv3'''a, hv3'''b, hv3'''c] at heval
          simp at heval

/-- Any product of two affine functions `L1 && L2` has `altMat = wedge2 a1 a2`. -/
theorem quadPoly_of_affine_mul {n : Nat} (c1 c2 : Bool) (a1 a2 : Fin n → Bool) :
    ∃ Q : QuadPoly n,
      (∀ x, evalQuad Q x = (xor c1 (xorSum n (fun i => a1 i && x i)) &&
                            xor c2 (xorSum n (fun i => a2 i && x i)))) ∧
      altMat Q = wedge2 a1 a2 := by
  have hq := isQuad_affine_mul (n := n)
    (f := fun x => xor c1 (xorSum n (fun i => a1 i && x i)))
    (g := fun x => xor c2 (xorSum n (fun i => a2 i && x i)))
    ⟨c1, a1, fun _ => rfl⟩ ⟨c2, a2, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ := hq
  refine ⟨Q, fun x => (hQ x).symm, ?_⟩
  funext i j
  have h2 := evalQuad_secondDeriv Q j i (zeroBit n)
  rw [← h2]
  have h1 : ∀ z, deriv1 (evalQuad Q) i z =
      xor (a1 i && xor c2 (xorSum n (fun t => a2 t && setCoord z i false t)))
          (xor c1 (xorSum n (fun t => a1 t && setCoord z i true t)) && a2 i) := by
    intro z
    rw [deriv1_congr (fun w => (hQ w).symm) i z, bool_leibniz_and_shift,
        deriv1_linear, deriv1_linear]
  rw [deriv1_congr h1 j (zeroBit n), deriv1_xor, deriv1_and_const_left, deriv1_and_const_right]
  by_cases hij : i = j
  · subst hij
    have hd1 : deriv1 (fun w => xor c2 (xorSum n (fun t => a2 t && setCoord w i false t))) i (zeroBit n) = false :=
      deriv1_indep _ i (fun x b => by rw [setCoord_idem]) (zeroBit n)
    have hd2 : deriv1 (fun w => xor c1 (xorSum n (fun t => a1 t && setCoord w i true t))) i (zeroBit n) = false :=
      deriv1_indep _ i (fun x b => by rw [setCoord_idem]) (zeroBit n)
    rw [hd1, hd2]
    unfold wedge2
    rw [bool_and_comm (a2 i) (a1 i), bool_xor_self]
    simp
  · rw [deriv1_setCoord_ne (fun w => xor c2 (xorSum n (fun t => a2 t && w t))) hij false (zeroBit n),
        deriv1_linear,
        deriv1_setCoord_ne (fun w => xor c1 (xorSum n (fun t => a1 t && w t))) hij true (zeroBit n),
        deriv1_linear]
    unfold wedge2
    rw [bool_and_comm (a1 j) (a2 i)]

/-- Product of 3 affine functions has degree `≤ 3`. -/
theorem isDegLe3_mul_three_affines {n : Nat} {L1 L2 L3 : BitString n → Bool}
    (h1 : IsAffine L1) (h2 : IsAffine L2) (h3 : IsAffine L3) :
    IsDegLe3 (fun x => (L1 x && L2 x) && L3 x) := by
  obtain ⟨c1, a1, h1'⟩ := h1
  obtain ⟨c2, a2, h2'⟩ := h2
  obtain ⟨c3, a3, h3'⟩ := h3
  obtain ⟨Q1, hQ1, _⟩ := quadPoly_of_affine_mul c1 c2 a1 a2
  let Q2 : QuadPoly n := ⟨c3, a3, fun _ _ => false⟩
  have hQ2 : ∀ x, evalQuad Q2 x = L3 x := fun x => by
    rw [h3' x]; unfold evalQuad Q2
    have hq : xorSum n (fun i => xorSum n (fun j => if i.val < j.val then false && (x i && x j) else false)) = false := by
      refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
      intro i; refine Eq.trans (xorSum_congr ?_) (xorSum_zero n); intro j; split <;> simp
    rw [hq, bool_xor_false]
  have halt2 : ∀ i j, altMat Q2 i j = false := fun i j => by
    unfold altMat Q2
    split
    · rfl
    · split <;> rfl
  refine isDegLe3_congr (f := fun x => evalQuad Q1 x && evalQuad Q2 x)
    (fun x => by dsimp only; rw [hQ1 x, hQ2 x, ← h1' x, ← h2' x]) ?_
  intro a b c d x
  rw [quad_mul_fourth_deriv_eq_wedge4 Q1 Q2 a b c d x]
  unfold wedge4
  simp [halt2]

/-- Product of 4 affine functions has 4th derivative equal to `wedge4 (l0 ∧ l1) (l2 ∧ l3)`. -/
theorem four_affine_mul_fourth_deriv_eq_det4 {n : Nat}
    (c0 c1 c2 c3 : Bool) (l0 l1 l2 l3 : Fin n → Bool)
    (a b c d : Fin n) (x : BitString n) :
    deriv1 (deriv1 (deriv1 (deriv1
      (fun z => (xor c0 (xorSum n (fun i => l0 i && z i)) &&
                 xor c1 (xorSum n (fun i => l1 i && z i))) &&
                (xor c2 (xorSum n (fun i => l2 i && z i)) &&
                 xor c3 (xorSum n (fun i => l3 i && z i)))) d) c) b) a x =
      wedge4 (wedge2 l0 l1) (wedge2 l2 l3) a b c d := by
  obtain ⟨Q1, hQ1, hA1⟩ := quadPoly_of_affine_mul c0 c1 l0 l1
  obtain ⟨Q2, hQ2, hA2⟩ := quadPoly_of_affine_mul c2 c3 l2 l3
  have hcongr : ∀ z, ((xor c0 (xorSum n (fun i => l0 i && z i)) &&
                       xor c1 (xorSum n (fun i => l1 i && z i))) &&
                      (xor c2 (xorSum n (fun i => l2 i && z i)) &&
                       xor c3 (xorSum n (fun i => l3 i && z i)))) =
      (evalQuad Q1 z && evalQuad Q2 z) := fun z => by rw [hQ1 z, hQ2 z]
  have h1 : ∀ z, deriv1 _ d z = deriv1 (fun w => evalQuad Q1 w && evalQuad Q2 w) d z :=
    fun z => deriv1_congr hcongr d z
  have h2 : ∀ z, deriv1 (deriv1 _ d) c z = deriv1 (deriv1 (fun w => evalQuad Q1 w && evalQuad Q2 w) d) c z :=
    fun z => deriv1_congr h1 c z
  have h3 : ∀ z, deriv1 (deriv1 (deriv1 _ d) c) b z =
      deriv1 (deriv1 (deriv1 (fun w => evalQuad Q1 w && evalQuad Q2 w) d) c) b z :=
    fun z => deriv1_congr h2 b z
  rw [deriv1_congr h3 a x, quad_mul_fourth_deriv_eq_wedge4, hA1, hA2]

/-- If three affine functions satisfy a nontrivial affine dependence `α L0 ⊕ β R0 ⊕ γ N1 = k`,
    their triple product `(L0 && R0) && N1` collapses to `IsQuad`. -/
theorem isQuad_affine_mul_of_affine_dep {n : Nat} {L0 R0 N1 : BitString n → Bool}
    (hL0 : IsAffine L0) (hR0 : IsAffine R0) (hN1 : IsAffine N1)
    (α β γ k : Bool) (hne : (α || β || γ) = true)
    (hdep : ∀ x, xor (α && L0 x) (xor (β && R0 x) (γ && N1 x)) = k) :
    IsQuad (fun x => (L0 x && R0 x) && N1 x) := by
  cases α <;> cases β <;> cases γ
  · cases hne
  · -- N1 = k
    have hEq : ∀ x, ((L0 x && R0 x) && N1 x) = (k && (L0 x && R0 x)) := by
      intro x; have hx := hdep x; simp at hx; rw [hx, bool_and_comm]
    obtain ⟨Q, hQ⟩ := isQuad_and_const k (isQuad_affine_mul hL0 hR0)
    exact ⟨Q, fun x => (hEq x).trans (hQ x)⟩
  · -- R0 = k
    have hEq : ∀ x, ((L0 x && R0 x) && N1 x) = (k && (L0 x && N1 x)) := by
      intro x; have hx := hdep x; simp at hx; rw [hx]
      cases L0 x <;> cases k <;> cases N1 x <;> rfl
    obtain ⟨Q, hQ⟩ := isQuad_and_const k (isQuad_affine_mul hL0 hN1)
    exact ⟨Q, fun x => (hEq x).trans (hQ x)⟩
  · -- R0 ⊕ N1 = k => R0 && N1 = (k ⊕ true) && R0
    have hEq : ∀ x, ((L0 x && R0 x) && N1 x) = (xor k true && (L0 x && R0 x)) := by
      intro x; have hx := hdep x; simp at hx
      generalize L0 x = a; generalize R0 x = b at hx ⊢; generalize N1 x = c at hx ⊢
      cases a <;> cases b <;> cases c <;> cases k <;> simp at hx ⊢
    obtain ⟨Q, hQ⟩ := isQuad_and_const (xor k true) (isQuad_affine_mul hL0 hR0)
    exact ⟨Q, fun x => (hEq x).trans (hQ x)⟩
  · -- L0 = k
    have hEq : ∀ x, ((L0 x && R0 x) && N1 x) = (k && (R0 x && N1 x)) := by
      intro x; have hx := hdep x; simp at hx; rw [hx]
      cases k <;> cases R0 x <;> cases N1 x <;> rfl
    obtain ⟨Q, hQ⟩ := isQuad_and_const k (isQuad_affine_mul hR0 hN1)
    exact ⟨Q, fun x => (hEq x).trans (hQ x)⟩
  · -- L0 ⊕ N1 = k => L0 && N1 = (k ⊕ true) && L0
    have hEq : ∀ x, ((L0 x && R0 x) && N1 x) = (xor k true && (L0 x && R0 x)) := by
      intro x; have hx := hdep x; simp at hx
      generalize L0 x = a at hx ⊢; generalize R0 x = b; generalize N1 x = c at hx ⊢
      cases a <;> cases b <;> cases c <;> cases k <;> simp at hx ⊢
    obtain ⟨Q, hQ⟩ := isQuad_and_const (xor k true) (isQuad_affine_mul hL0 hR0)
    exact ⟨Q, fun x => (hEq x).trans (hQ x)⟩
  · -- L0 ⊕ R0 = k => L0 && R0 = (k ⊕ true) && L0
    have hEq : ∀ x, ((L0 x && R0 x) && N1 x) = (xor k true && (L0 x && N1 x)) := by
      intro x; have hx := hdep x; simp at hx
      generalize L0 x = a at hx ⊢; generalize R0 x = b at hx ⊢; generalize N1 x = c
      cases a <;> cases b <;> cases c <;> cases k <;> simp at hx ⊢
    obtain ⟨Q, hQ⟩ := isQuad_and_const (xor k true) (isQuad_affine_mul hL0 hN1)
    exact ⟨Q, fun x => (hEq x).trans (hQ x)⟩
  · -- L0 ⊕ R0 ⊕ N1 = k => (L0 && R0) && N1 = k && (L0 && R0)
    have hEq : ∀ x, ((L0 x && R0 x) && N1 x) = (k && (L0 x && R0 x)) := by
      intro x; have hx := hdep x; simp at hx
      generalize L0 x = a at hx ⊢; generalize R0 x = b at hx ⊢; generalize N1 x = c at hx ⊢
      cases a <;> cases b <;> cases c <;> cases k <;> simp at hx ⊢
    obtain ⟨Q, hQ⟩ := isQuad_and_const k (isQuad_affine_mul hL0 hR0)
    exact ⟨Q, fun x => (hEq x).trans (hQ x)⟩

/-! ### Helper Lemmas for Theorem 16B.1 (`MC ≤ 3` Cubic Divisibility) -/

theorem exists_true_of_ne_zero {n : Nat} {u : Fin n → Bool} (hu : u ≠ (fun _ => false)) :
    ∃ i : Fin n, u i = true := by
  cases hfind : findFin n u with
  | none =>
    exfalso; apply hu; funext i; exact findFin_none hfind i
  | some i =>
    exact ⟨i, findFin_some hfind⟩

/-- Every 1-AND circuit computes quadratic outputs. -/
theorem isQuad_of_mc_le_1 {n m : Nat} {F : Fin m → BitString n → Bool}
    (hMC : HasMC F 1) (r : Fin m) : IsQuad (F r) := by
  obtain ⟨C, hC⟩ := hMC
  have hg0 : IsQuad (fun x => evalGates C x ⟨0, by omega⟩) := by
    have heq : (fun x => evalGates C x ⟨0, by omega⟩) =
        (fun x => xor (C.gates ⟨0, by omega⟩).lConst
                      (xorSum n (fun i => (C.gates ⟨0, by omega⟩).lIn i && x i)) &&
                  xor (C.gates ⟨0, by omega⟩).rConst
                      (xorSum n (fun i => (C.gates ⟨0, by omega⟩).rIn i && x i))) := by
      funext x; exact evalGates_zero C x
    rw [heq]
    exact isQuad_affine_mul ⟨_, _, fun _ => rfl⟩ ⟨_, _, fun _ => rfl⟩
  have hq : IsQuad (fun x => evalCircuit C x r) := by
    unfold evalCircuit
    have hsum1 : ∀ x, xorSum 1 (fun j => (C.outputs r).oGate j && evalGates C x j) =
        ((C.outputs r).oGate ⟨0, by omega⟩ && evalGates C x ⟨0, by omega⟩) :=
      fun x => by simp [xorSum]
    obtain ⟨Q, hQ⟩ := isQuad_xor
      (isQuad_of_isAffine ⟨(C.outputs r).oConst, (C.outputs r).oIn, fun _ => rfl⟩)
      (isQuad_and_const ((C.outputs r).oGate ⟨0, by omega⟩) hg0)
    refine ⟨Q, fun x => ?_⟩
    dsimp only
    rw [hsum1 x, ← bool_xor_assoc]
    exact hQ x
  obtain ⟨Q, hQ⟩ := hq
  exact ⟨Q, fun x => (hC x r).symm.trans (hQ x)⟩

/-- Any degree-`≤ 3` function with `HasMC · 2` is either already quadratic or drops to quadratic
    on a nonzero hyperplane. -/
theorem mc2_cubic_divisibility_or_quad {n : Nat} {f : BitString n → Bool}
    (hdeg : IsDegLe3 f) (hMC : HasMC (fun _ : Fin 1 => f) 2) :
    IsQuad f ∨ ∃ u : BitString n, (∃ i : Fin n, u i = true) ∧
      ∀ b : Bool, IsQuad (restrictHyperplane f u b) := by
  rcases mc_first_gate_hyperplane_elim hMC with h1 | ⟨u, _, hu_ne, _, _, helim⟩
  · exact Or.inl (isQuad_of_mc_le_1 h1 ⟨0, by omega⟩)
  · have hu : ∃ i : Fin n, u i = true := exists_true_of_ne_zero hu_ne
    have h1 : HasMC (fun _ : Fin 1 => restrictHyperplane f u false) 1 :=
      helim n (hyperplaneProjMap u false) false (Or.inl (hyperplaneProjMap_dot_eq u false hu))
    have hq0 : IsQuad (restrictHyperplane f u false) := isQuad_of_mc_le_1 h1 ⟨0, by omega⟩
    exact Or.inr ⟨u, hu, restrictHyperplane_shift_isQuad hdeg hu hq0⟩

/-- Gate-0 non-affineness implies its two linear masks `l0, r0` are linearly independent. -/
theorem affine_of_gate0_dep {n : Nat} (cL cR : Bool) (l r : Fin n → Bool)
    (hdep : l = (fun _ => false) ∨ r = (fun _ => false) ∨ l = r) :
    IsAffine (fun x => xor cL (xorSum n (fun i => l i && x i)) &&
                       xor cR (xorSum n (fun i => r i && x i))) := by
  rcases hdep with rfl | rfl | rfl
  · refine ⟨cL && cR, fun i => cL && r i, fun x => ?_⟩
    dsimp only
    have h0 : xorSum n (fun i => false && x i) = false :=
      Eq.trans (xorSum_congr (fun _ => rfl)) (xorSum_zero n)
    rw [h0, bool_xor_false, bool_and_xor_left, xorSum_scale_left]
  · refine ⟨cL && cR, fun i => l i && cR, fun x => ?_⟩
    dsimp only
    have h0 : xorSum n (fun i => false && x i) = false :=
      Eq.trans (xorSum_congr (fun _ => rfl)) (xorSum_zero n)
    rw [h0, bool_xor_false, bool_and_xor_right, xorSum_scale_right]
  · refine ⟨cL && cR, fun i => decide (cL = cR) && l i, fun x => ?_⟩
    dsimp only
    rw [bool_and_xor_same, xorSum_scale_left]

/-- Restricting a rank-2 product `L && R` to `u · x = b` where `u ∈ {l, r, l ⊕ r}` makes it affine. -/
theorem isAffine_restrict_rank2 {n : Nat} (cL cR : Bool) (l r : Fin n → Bool)
    (u : BitString n) (hu : ∃ i, u i = true) (b : Bool)
    (hin : u = l ∨ u = r ∨ u = (fun i => xor (l i) (r i))) :
    IsAffine (restrictHyperplane (fun x => xor cL (xorSum n (fun i => l i && x i)) &&
                                           xor cR (xorSum n (fun i => r i && x i))) u b) := by
  let H := hyperplaneProjMap u b
  have hdot : ∀ x, xorSum n (fun i => u i && evalAffine H x i) = b :=
    hyperplaneProjMap_dot_eq u b hu
  rcases hin with rfl | rfl | rfl
  · have hEq : ∀ x, restrictHyperplane (fun z => xor cL (xorSum n (fun i => u i && z i)) &&
        xor cR (xorSum n (fun i => r i && z i))) u b x =
        ((xor cL b) && xor cR (xorSum n (fun i => r i && evalAffine H x i))) :=
      fun x => by unfold restrictHyperplane; dsimp only; rw [hdot x]
    obtain ⟨c, a, hca⟩ := isAffine_and_const (xor cL b)
      (isAffine_comp_affineMap H ⟨cR, r, fun _ => rfl⟩)
    exact ⟨c, a, fun x => (hEq x).trans (hca x)⟩
  · have hEq : ∀ x, restrictHyperplane (fun z => xor cL (xorSum n (fun i => l i && z i)) &&
        xor cR (xorSum n (fun i => u i && z i))) u b x =
        ((xor cR b) && xor cL (xorSum n (fun i => l i && evalAffine H x i))) :=
      fun x => by unfold restrictHyperplane; dsimp only; rw [hdot x, bool_and_comm]
    obtain ⟨c, a, hca⟩ := isAffine_and_const (xor cR b)
      (isAffine_comp_affineMap H ⟨cL, l, fun _ => rfl⟩)
    exact ⟨c, a, fun x => (hEq x).trans (hca x)⟩
  · have hr_eq : ∀ x, xorSum n (fun i => r i && evalAffine H x i) =
        xor b (xorSum n (fun i => l i && evalAffine H x i)) := by
      intro x
      have hsum : xor (xorSum n (fun i => l i && evalAffine H x i))
                      (xorSum n (fun i => r i && evalAffine H x i)) = b := by
        rw [← xorSum_xor]
        refine Eq.trans (xorSum_congr (fun i => (bool_and_xor_right _ _ _).symm)) (hdot x)
      have h := congrArg (xor (xorSum n (fun i => l i && evalAffine H x i))) hsum
      rw [bool_xor_cancel_left, bool_xor_comm] at h
      exact h
    have hEq : ∀ x, restrictHyperplane (fun z => xor cL (xorSum n (fun i => l i && z i)) &&
        xor cR (xorSum n (fun i => r i && z i))) (fun i => xor (l i) (r i)) b x =
        xor (cL && xor cR b)
            (decide (cL = xor cR b) && xorSum n (fun i => l i && evalAffine H x i)) := by
      intro x
      unfold restrictHyperplane; dsimp only
      rw [hr_eq x, ← bool_xor_assoc, bool_and_xor_same]
    obtain ⟨c, a, hca⟩ := isAffine_xor (isAffine_const (cL && xor cR b))
      (isAffine_and_const (decide (cL = xor cR b))
        (isAffine_comp_affineMap H ⟨false, l, fun _ => (bool_false_xor _).symm⟩))
    exact ⟨c, a, fun x => (hEq x).trans (hca x)⟩

/-- Helper: Major Case 1 of Theorem 16B.1 (`g0` and `g1` both depth-1, i.e., `g1` omits `g0`). -/
theorem mc3_depth1_g1_cubic_divisibility_or_quad {n : Nat} {f : BitString n → Bool}
    (hdeg : IsDegLe3 f)
    (Aout L0 R0 A1 B1 A2 B2 : BitString n → Bool)
    (hAout : IsAffine Aout)
    (cL0 cR0 cA1 cB1 cA2 cB2 : Bool) (l0 r0 l1 r1 a2 b2 : Fin n → Bool)
    (hL0 : ∀ x, L0 x = xor cL0 (xorSum n (fun i => l0 i && x i)))
    (hR0 : ∀ x, R0 x = xor cR0 (xorSum n (fun i => r0 i && x i)))
    (hA1 : ∀ x, A1 x = xor cA1 (xorSum n (fun i => l1 i && x i)))
    (hB1 : ∀ x, B1 x = xor cB1 (xorSum n (fun i => r1 i && x i)))
    (hA2 : ∀ x, A2 x = xor cA2 (xorSum n (fun i => a2 i && x i)))
    (hB2 : ∀ x, B2 x = xor cB2 (xorSum n (fun i => b2 i && x i)))
    (o0 o1 p0 p1 q0 q1 : Bool)
    (hf : ∀ x,
      let g0 := L0 x && R0 x
      let g1 := A1 x && B1 x
      let Q1 := xor (A2 x) (xor (p0 && g0) (p1 && g1))
      let Q2 := xor (B2 x) (xor (q0 && g0) (q1 && g1))
      f x = xor (Aout x) (xor (o0 && g0) (xor (o1 && g1) (Q1 && Q2)))) :
    IsQuad f ∨ ∃ u : BitString n, (∃ i : Fin n, u i = true) ∧
      ∀ b : Bool, IsQuad (restrictHyperplane f u b) := by
  let g0 : BitString n → Bool := fun x => L0 x && R0 x
  let g1 : BitString n → Bool := fun x => A1 x && B1 x
  let Q1 : BitString n → Bool := fun x => xor (A2 x) (xor (p0 && g0 x) (p1 && g1 x))
  let Q2 : BitString n → Bool := fun x => xor (B2 x) (xor (q0 && g0 x) (q1 && g1 x))
  have hg0_quad : IsQuad g0 := isQuad_affine_mul ⟨cL0, l0, hL0⟩ ⟨cR0, r0, hR0⟩
  have hg1_quad : IsQuad g1 := isQuad_affine_mul ⟨cA1, l1, hA1⟩ ⟨cB1, r1, hB1⟩
  have hQ1_quad : IsQuad Q1 :=
    isQuad_xor (isQuad_of_isAffine ⟨cA2, a2, hA2⟩)
      (isQuad_xor (isQuad_and_const p0 hg0_quad) (isQuad_and_const p1 hg1_quad))
  have hQ2_quad : IsQuad Q2 :=
    isQuad_xor (isQuad_of_isAffine ⟨cB2, b2, hB2⟩)
      (isQuad_xor (isQuad_and_const q0 hg0_quad) (isQuad_and_const q1 hg1_quad))
  -- Helper: if Q1 * Q2 = Q * A where Q is quad and A is affine, done!
  have hkill_aff : ∀ (Q A : BitString n → Bool), IsQuad Q → IsAffine A →
      (∀ x, (Q1 x && Q2 x) = (Q x && A x)) →
      IsQuad f ∨ ∃ u : BitString n, (∃ i : Fin n, u i = true) ∧
        ∀ b : Bool, IsQuad (restrictHyperplane f u b) := by
    intro Q A hQ hA hEq
    obtain ⟨cA, uA, hAu⟩ := hA
    by_cases hu0 : uA = (fun _ => false)
    · left
      have hAc : ∀ x, A x = cA := fun x => by
        rw [hAu x, hu0]
        have hs : xorSum n (fun i => false && x i) = false :=
          Eq.trans (xorSum_congr (fun _ => rfl)) (xorSum_zero n)
        rw [hs, bool_xor_false]
      have hq : IsQuad (fun x => xor (Aout x) (xor (o0 && g0 x) (xor (o1 && g1 x) (cA && Q x)))) :=
        isQuad_xor (isQuad_of_isAffine hAout)
          (isQuad_xor (isQuad_and_const o0 hg0_quad)
            (isQuad_xor (isQuad_and_const o1 hg1_quad) (isQuad_and_const cA hQ)))
      obtain ⟨Qf, hQf⟩ := hq
      refine ⟨Qf, fun x => ?_⟩
      rw [hf x, hEq x, hAc x, bool_and_comm (Q x) cA]
      exact hQf x
    · right
      have hu : ∃ i, uA i = true := exists_true_of_ne_zero hu0
      refine ⟨uA, hu, restrictHyperplane_shift_isQuad (b0 := cA) hdeg hu ?_⟩
      have hAz : ∀ x, restrictHyperplane A uA cA x = false := by
        intro x; unfold restrictHyperplane; rw [hAu, hyperplaneProjMap_dot_eq uA cA hu x, bool_xor_self]
      have hq : IsQuad (restrictHyperplane (fun x => xor (Aout x) (xor (o0 && g0 x) (o1 && g1 x))) uA cA) :=
        isQuad_comp_affineMap (hyperplaneProjMap uA cA)
          (isQuad_xor (isQuad_of_isAffine hAout)
            (isQuad_xor (isQuad_and_const o0 hg0_quad) (isQuad_and_const o1 hg1_quad)))
      obtain ⟨Qf, hQf⟩ := hq
      refine ⟨Qf, fun x => ?_⟩
      unfold restrictHyperplane
      rw [hf, hEq]
      have hAx : A (evalAffine (hyperplaneProjMap uA cA) x) = false := hAz x
      rw [hAx, bool_and_false, bool_xor_false]
      exact hQf x
  -- Subcase 1: g0 is affine => kill g1 (or f is quad if g1 is also affine)
  by_cases hg0_dep : l0 = (fun _ => false) ∨ r0 = (fun _ => false) ∨ l0 = r0
  · have hg0_aff : IsAffine g0 := by
      have heq : g0 = (fun x => xor cL0 (xorSum n (fun i => l0 i && x i)) &&
                                xor cR0 (xorSum n (fun i => r0 i && x i))) :=
        funext (fun x => by dsimp [g0]; rw [hL0 x, hR0 x])
      rw [heq]; exact affine_of_gate0_dep cL0 cR0 l0 r0 hg0_dep
    by_cases hg1_dep : l1 = (fun _ => false) ∨ r1 = (fun _ => false) ∨ l1 = r1
    · left
      have hg1_aff : IsAffine g1 := by
        have heq : g1 = (fun x => xor cA1 (xorSum n (fun i => l1 i && x i)) &&
                                  xor cB1 (xorSum n (fun i => r1 i && x i))) :=
          funext (fun x => by dsimp [g1]; rw [hA1 x, hB1 x])
        rw [heq]; exact affine_of_gate0_dep cA1 cB1 l1 r1 hg1_dep
      have hQ1_aff : IsAffine Q1 :=
        isAffine_xor ⟨cA2, a2, hA2⟩ (isAffine_xor (isAffine_and_const p0 hg0_aff) (isAffine_and_const p1 hg1_aff))
      have hQ2_aff : IsAffine Q2 :=
        isAffine_xor ⟨cB2, b2, hB2⟩ (isAffine_xor (isAffine_and_const q0 hg0_aff) (isAffine_and_const q1 hg1_aff))
      obtain ⟨Qf, hQf⟩ := isQuad_xor (isQuad_of_isAffine hAout)
        (isQuad_xor (isQuad_and_const o0 hg0_quad)
          (isQuad_xor (isQuad_and_const o1 hg1_quad) (isQuad_affine_mul hQ1_aff hQ2_aff)))
      exact ⟨Qf, fun x => (hf x).trans (hQf x)⟩
    · right
      have hl1_ne : l1 ≠ (fun _ => false) := fun h => hg1_dep (Or.inl h)
      have hu : ∃ i, l1 i = true := exists_true_of_ne_zero hl1_ne
      refine ⟨l1, hu, restrictHyperplane_shift_isQuad (b0 := false) hdeg hu ?_⟩
      have hg1_r : IsAffine (restrictHyperplane g1 l1 false) := by
        have heq : g1 = (fun x => xor cA1 (xorSum n (fun i => l1 i && x i)) &&
                                  xor cB1 (xorSum n (fun i => r1 i && x i))) :=
          funext (fun x => by dsimp [g1]; rw [hA1 x, hB1 x])
        rw [heq]; exact isAffine_restrict_rank2 cA1 cB1 l1 r1 l1 hu false (Or.inl rfl)
      have hg0_r : IsAffine (restrictHyperplane g0 l1 false) :=
        isAffine_comp_affineMap (hyperplaneProjMap l1 false) hg0_aff
      have hQ1_r : IsAffine (restrictHyperplane Q1 l1 false) :=
        isAffine_xor (isAffine_comp_affineMap _ ⟨cA2, a2, hA2⟩)
          (isAffine_xor (isAffine_and_const p0 hg0_r) (isAffine_and_const p1 hg1_r))
      have hQ2_r : IsAffine (restrictHyperplane Q2 l1 false) :=
        isAffine_xor (isAffine_comp_affineMap _ ⟨cB2, b2, hB2⟩)
          (isAffine_xor (isAffine_and_const q0 hg0_r) (isAffine_and_const q1 hg1_r))
      obtain ⟨Qf, hQf⟩ := isQuad_xor (isQuad_of_isAffine (isAffine_comp_affineMap _ hAout))
        (isQuad_xor (isQuad_and_const o0 (isQuad_of_isAffine hg0_r))
          (isQuad_xor (isQuad_and_const o1 (isQuad_of_isAffine hg1_r))
            (isQuad_affine_mul hQ1_r hQ2_r)))
      exact ⟨Qf, fun x => (hf _).trans (hQf x)⟩
  -- Subcase 2: g1 is affine => kill g0!
  · by_cases hg1_dep : l1 = (fun _ => false) ∨ r1 = (fun _ => false) ∨ l1 = r1
    · right
      have hl0_ne : l0 ≠ (fun _ => false) := fun h => hg0_dep (Or.inl h)
      have hu : ∃ i, l0 i = true := exists_true_of_ne_zero hl0_ne
      refine ⟨l0, hu, restrictHyperplane_shift_isQuad (b0 := false) hdeg hu ?_⟩
      have hg0_r : IsAffine (restrictHyperplane g0 l0 false) := by
        have heq : g0 = (fun x => xor cL0 (xorSum n (fun i => l0 i && x i)) &&
                                  xor cR0 (xorSum n (fun i => r0 i && x i))) :=
          funext (fun x => by dsimp [g0]; rw [hL0 x, hR0 x])
        rw [heq]; exact isAffine_restrict_rank2 cL0 cR0 l0 r0 l0 hu false (Or.inl rfl)
      have hg1_aff : IsAffine g1 := by
        have heq : g1 = (fun x => xor cA1 (xorSum n (fun i => l1 i && x i)) &&
                                  xor cB1 (xorSum n (fun i => r1 i && x i))) :=
          funext (fun x => by dsimp [g1]; rw [hA1 x, hB1 x])
        rw [heq]; exact affine_of_gate0_dep cA1 cB1 l1 r1 hg1_dep
      have hg1_r : IsAffine (restrictHyperplane g1 l0 false) :=
        isAffine_comp_affineMap (hyperplaneProjMap l0 false) hg1_aff
      have hQ1_r : IsAffine (restrictHyperplane Q1 l0 false) :=
        isAffine_xor (isAffine_comp_affineMap _ ⟨cA2, a2, hA2⟩)
          (isAffine_xor (isAffine_and_const p0 hg0_r) (isAffine_and_const p1 hg1_r))
      have hQ2_r : IsAffine (restrictHyperplane Q2 l0 false) :=
        isAffine_xor (isAffine_comp_affineMap _ ⟨cB2, b2, hB2⟩)
          (isAffine_xor (isAffine_and_const q0 hg0_r) (isAffine_and_const q1 hg1_r))
      obtain ⟨Qf, hQf⟩ := isQuad_xor (isQuad_of_isAffine (isAffine_comp_affineMap _ hAout))
        (isQuad_xor (isQuad_and_const o0 (isQuad_of_isAffine hg0_r))
          (isQuad_xor (isQuad_and_const o1 (isQuad_of_isAffine hg1_r))
            (isQuad_affine_mul hQ1_r hQ2_r)))
      exact ⟨Qf, fun x => (hf _).trans (hQf x)⟩
    -- Subcase 3: BOTH g0 and g1 are genuinely rank-2!
    · by_cases hp : p0 = false ∧ p1 = false
      · apply hkill_aff Q2 A2 hQ2_quad ⟨cA2, a2, hA2⟩
        intro x; dsimp only [Q1]; rw [hp.1, hp.2]; simp [bool_and_comm]
      · by_cases hq : q0 = false ∧ q1 = false
        · apply hkill_aff Q1 B2 hQ1_quad ⟨cB2, b2, hB2⟩
          intro x; dsimp only [Q2]; rw [hq.1, hq.2]; simp
        · by_cases hpq : p0 = q0 ∧ p1 = q1
          · apply hkill_aff Q1 (fun x => xor true (xor (A2 x) (B2 x))) hQ1_quad
              (isAffine_xor (isAffine_const true) (isAffine_xor ⟨cA2, a2, hA2⟩ ⟨cB2, b2, hB2⟩))
            intro x
            dsimp only [Q1, Q2]
            rw [hpq.1, hpq.2]
            generalize A2 x = a; generalize B2 x = b
            generalize xor (q0 && g0 x) (q1 && g1 x) = s
            cases a <;> cases b <;> cases s <;> rfl
          · -- (p0, p1) and (q0, q1) are nonzero and distinct => wedge4 ω_g0 ω_g1 = 0!
            have hdet : xor (p0 && q1) (p1 && q0) = true := by
              cases p0 <;> cases p1 <;> cases q0 <;> cases q1 <;> simp_all
            have hprod_deg : IsDegLe3 (fun x => Q1 x && Q2 x) := by
              have hEq : ∀ x, (Q1 x && Q2 x) =
                  xor (f x) (xor (Aout x) (xor (o0 && g0 x) (o1 && g1 x))) := by
                intro x; rw [hf x]
                generalize Aout x = a; generalize (o0 && g0 x) = b
                generalize (o1 && g1 x) = c; generalize (Q1 x && Q2 x) = d
                cases a <;> cases b <;> cases c <;> cases d <;> rfl
              exact isDegLe3_congr (fun x => (hEq x).symm)
                (isDegLe3_xor hdeg
                  (isDegLe3_of_isQuad
                    (isQuad_xor (isQuad_of_isAffine hAout)
                      (isQuad_xor (isQuad_and_const o0 hg0_quad) (isQuad_and_const o1 hg1_quad)))))
            obtain ⟨Qg0, hQg0, hAg0⟩ := quadPoly_of_affine_mul cL0 cR0 l0 r0
            obtain ⟨Qg1, hQg1, hAg1⟩ := quadPoly_of_affine_mul cA1 cB1 l1 r1
            have hg0_eq : ∀ x, g0 x = evalQuad Qg0 x := fun x => by dsimp [g0]; rw [hL0 x, hR0 x, hQg0 x]
            have hg1_eq : ∀ x, g1 x = evalQuad Qg1 x := fun x => by dsimp [g1]; rw [hA1 x, hB1 x, hQg1 x]
            let QP1 : QuadPoly n := {
              const := xor cA2 (xor (p0 && Qg0.const) (p1 && Qg1.const))
              lin := fun i => xor (a2 i) (xor (p0 && Qg0.lin i) (p1 && Qg1.lin i))
              quad := fun i j => xor (p0 && Qg0.quad i j) (p1 && Qg1.quad i j)
            }
            let QP2 : QuadPoly n := {
              const := xor cB2 (xor (q0 && Qg0.const) (q1 && Qg1.const))
              lin := fun i => xor (b2 i) (xor (q0 && Qg0.lin i) (q1 && Qg1.lin i))
              quad := fun i j => xor (q0 && Qg0.quad i j) (q1 && Qg1.quad i j)
            }
            have hQP1_alt : altMat QP1 = (fun i j => xor (p0 && wedge2 l0 r0 i j) (p1 && wedge2 l1 r1 i j)) := by
              funext i j; unfold altMat QP1; rw [← hAg0, ← hAg1]; unfold altMat
              by_cases h1 : i.val < j.val
              · simp [h1]
              · by_cases h2 : j.val < i.val <;> simp [h1, h2]
            have hQP2_alt : altMat QP2 = (fun i j => xor (q0 && wedge2 l0 r0 i j) (q1 && wedge2 l1 r1 i j)) := by
              funext i j; unfold altMat QP2; rw [← hAg0, ← hAg1]; unfold altMat
              by_cases h1 : i.val < j.val
              · simp [h1]
              · by_cases h2 : j.val < i.val <;> simp [h1, h2]
            have hQP1_eval : ∀ x, Q1 x = evalQuad QP1 x := by
              intro x; dsimp only [Q1]; rw [hA2 x, hg0_eq x, hg1_eq x]
              unfold evalQuad QP1; dsimp only
              have hl : xorSum n (fun i => xor (a2 i) (xor (p0 && Qg0.lin i) (p1 && Qg1.lin i)) && x i) =
                  xor (xorSum n (fun i => a2 i && x i))
                      (xor (p0 && xorSum n (fun i => Qg0.lin i && x i))
                           (p1 && xorSum n (fun i => Qg1.lin i && x i))) := by
                rw [← xorSum_scale_left, ← xorSum_scale_left, ← xorSum_xor, ← xorSum_xor]
                apply xorSum_congr; intro i
                rw [bool_and_xor_right, bool_and_xor_right]
              have hqd : xorSum n (fun i => xorSum n (fun j =>
                    if i.val < j.val then xor (p0 && Qg0.quad i j) (p1 && Qg1.quad i j) && (x i && x j) else false)) =
                  xor (p0 && xorSum n (fun i => xorSum n (fun j => if i.val < j.val then Qg0.quad i j && (x i && x j) else false)))
                      (p1 && xorSum n (fun i => xorSum n (fun j => if i.val < j.val then Qg1.quad i j && (x i && x j) else false))) := by
                rw [← xorSum_and_left, ← xorSum_and_left, ← xorSum_xor]
                apply xorSum_congr; intro i
                rw [← xorSum_and_left, ← xorSum_and_left, ← xorSum_xor]
                apply xorSum_congr; intro j
                by_cases hlt : i.val < j.val
                · simp only [hlt, ↓reduceIte]
                  rw [bool_and_xor_right, bool_and_assoc, bool_and_assoc]
                · simp [hlt]
              rw [hl, hqd]
              generalize xorSum n (fun i => a2 i && x i) = LA
              generalize Qg0.const = c0; generalize Qg1.const = c1
              generalize xorSum n (fun i => Qg0.lin i && x i) = L0s
              generalize xorSum n (fun i => Qg1.lin i && x i) = L1s
              generalize xorSum n (fun i => xorSum n (fun j => if i.val < j.val then Qg0.quad i j && (x i && x j) else false)) = D0
              generalize xorSum n (fun i => xorSum n (fun j => if i.val < j.val then Qg1.quad i j && (x i && x j) else false)) = D1
              cases cA2 <;> cases LA <;> cases p0 <;> cases p1 <;> cases c0 <;> cases c1 <;>
                cases L0s <;> cases L1s <;> cases D0 <;> cases D1 <;> rfl
            have hQP2_eval : ∀ x, Q2 x = evalQuad QP2 x := by
              intro x; dsimp only [Q2]; rw [hB2 x, hg0_eq x, hg1_eq x]
              unfold evalQuad QP2; dsimp only
              have hl : xorSum n (fun i => xor (b2 i) (xor (q0 && Qg0.lin i) (q1 && Qg1.lin i)) && x i) =
                  xor (xorSum n (fun i => b2 i && x i))
                      (xor (q0 && xorSum n (fun i => Qg0.lin i && x i))
                           (q1 && xorSum n (fun i => Qg1.lin i && x i))) := by
                rw [← xorSum_scale_left, ← xorSum_scale_left, ← xorSum_xor, ← xorSum_xor]
                apply xorSum_congr; intro i
                rw [bool_and_xor_right, bool_and_xor_right]
              have hqd : xorSum n (fun i => xorSum n (fun j =>
                    if i.val < j.val then xor (q0 && Qg0.quad i j) (q1 && Qg1.quad i j) && (x i && x j) else false)) =
                  xor (q0 && xorSum n (fun i => xorSum n (fun j => if i.val < j.val then Qg0.quad i j && (x i && x j) else false)))
                      (q1 && xorSum n (fun i => xorSum n (fun j => if i.val < j.val then Qg1.quad i j && (x i && x j) else false))) := by
                rw [← xorSum_and_left, ← xorSum_and_left, ← xorSum_xor]
                apply xorSum_congr; intro i
                rw [← xorSum_and_left, ← xorSum_and_left, ← xorSum_xor]
                apply xorSum_congr; intro j
                by_cases hlt : i.val < j.val
                · simp only [hlt, ↓reduceIte]
                  rw [bool_and_xor_right, bool_and_assoc, bool_and_assoc]
                · simp [hlt]
              rw [hl, hqd]
              generalize xorSum n (fun i => b2 i && x i) = LB
              generalize Qg0.const = c0; generalize Qg1.const = c1
              generalize xorSum n (fun i => Qg0.lin i && x i) = L0s
              generalize xorSum n (fun i => Qg1.lin i && x i) = L1s
              generalize xorSum n (fun i => xorSum n (fun j => if i.val < j.val then Qg0.quad i j && (x i && x j) else false)) = D0
              generalize xorSum n (fun i => xorSum n (fun j => if i.val < j.val then Qg1.quad i j && (x i && x j) else false)) = D1
              cases cB2 <;> cases LB <;> cases q0 <;> cases q1 <;> cases c0 <;> cases c1 <;>
                cases L0s <;> cases L1s <;> cases D0 <;> cases D1 <;> rfl
            have hwedge0 : ∀ a b c d : Fin n, wedge4 (wedge2 l0 r0) (wedge2 l1 r1) a b c d = false := by
              intro a b c d
              have h4 := isDegLe3_congr (fun z => by rw [hQP1_eval z, hQP2_eval z]) hprod_deg a b c d (zeroBit n)
              rw [quad_mul_fourth_deriv_eq_wedge4 QP1 QP2 a b c d (zeroBit n),
                  hQP1_alt, hQP2_alt] at h4
              rw [wedge4_xor_left, wedge4_xor_right, wedge4_xor_right,
                  wedge4_and_const_left, wedge4_and_const_right, wedge4_self,
                  wedge4_and_const_left, wedge4_and_const_right,
                  wedge4_and_const_left, wedge4_and_const_right,
                  wedge4_and_const_left, wedge4_and_const_right, wedge4_self,
                  wedge4_comm (wedge2 l1 r1) (wedge2 l0 r0)] at h4
              simp only [bool_and_false, bool_false_xor, bool_xor_false] at h4
              rw [← bool_and_assoc, ← bool_and_assoc, ← bool_and_xor_right, hdet, bool_true_and] at h4
              exact h4
            obtain ⟨α0, α1, α2, α3, hne, hlin⟩ := det4_zero_implies_linDep l0 r0 l1 r1 hwedge0
            let u : BitString n := fun i => xor (α0 && l0 i) (α1 && r0 i)
            have hu_eq2 : u = (fun i => xor (α2 && l1 i) (α3 && r1 i)) := by
              funext i
              have hi := hlin i
              dsimp only [u]
              generalize xor (α0 && l0 i) (α1 && r0 i) = X at hi ⊢
              generalize xor (α2 && l1 i) (α3 && r1 i) = Y at hi ⊢
              cases X <;> cases Y <;> simp at hi ⊢
            have hu_ne : u ≠ (fun _ => false) := by
              intro hu0
              have h01 : α0 = false ∧ α1 = false := by
                cases hα0 : α0 <;> cases hα1 : α1
                · exact ⟨rfl, rfl⟩
                · exfalso; apply hg0_dep; right; left; funext i
                  have hi := congrFun hu0 i; dsimp [u] at hi; rw [hα0, hα1] at hi; simpa using hi
                · exfalso; apply hg0_dep; left; funext i
                  have hi := congrFun hu0 i; dsimp [u] at hi; rw [hα0, hα1] at hi; simpa using hi
                · exfalso; apply hg0_dep; right; right; funext i
                  have hi := congrFun hu0 i; dsimp [u] at hi; rw [hα0, hα1] at hi
                  cases hl : l0 i <;> cases hr : r0 i <;> simp [hl, hr] at hi ⊢
              have h23 : α2 = false ∧ α3 = false := by
                rw [hu_eq2] at hu0
                cases hα2 : α2 <;> cases hα3 : α3
                · exact ⟨rfl, rfl⟩
                · exfalso; apply hg1_dep; right; left; funext i
                  have hi := congrFun hu0 i; rw [hα2, hα3] at hi; simpa using hi
                · exfalso; apply hg1_dep; left; funext i
                  have hi := congrFun hu0 i; rw [hα2, hα3] at hi; simpa using hi
                · exfalso; apply hg1_dep; right; right; funext i
                  have hi := congrFun hu0 i; rw [hα2, hα3] at hi
                  cases hl : l1 i <;> cases hr : r1 i <;> simp [hl, hr] at hi ⊢
              rw [h01.1, h01.2, h23.1, h23.2] at hne; cases hne
            have hu : ∃ i, u i = true := exists_true_of_ne_zero hu_ne
            have hin0 : u = l0 ∨ u = r0 ∨ u = (fun i => xor (l0 i) (r0 i)) := by
              cases hα0 : α0 <;> cases hα1 : α1
              · exfalso; apply hu_ne; funext i; dsimp [u]; rw [hα0, hα1]; rfl
              · right; left; funext i; dsimp [u]; rw [hα0, hα1]; simp
              · left; funext i; dsimp [u]; rw [hα0, hα1]; simp
              · right; right; funext i; dsimp [u]; rw [hα0, hα1]; simp
            have hin1 : u = l1 ∨ u = r1 ∨ u = (fun i => xor (l1 i) (r1 i)) := by
              rw [hu_eq2] at hu_ne ⊢
              cases hα2 : α2 <;> cases hα3 : α3
              · exfalso; apply hu_ne; funext i; rw [hα2, hα3]; rfl
              · right; left; funext i; simp
              · left; funext i; simp
              · right; right; funext i; simp
            right
            refine ⟨u, hu, restrictHyperplane_shift_isQuad (b0 := false) hdeg hu ?_⟩
            have hg0_r : IsAffine (restrictHyperplane g0 u false) := by
              have heq : g0 = (fun x => xor cL0 (xorSum n (fun i => l0 i && x i)) &&
                                        xor cR0 (xorSum n (fun i => r0 i && x i))) :=
                funext (fun x => by dsimp [g0]; rw [hL0 x, hR0 x])
              rw [heq]; exact isAffine_restrict_rank2 cL0 cR0 l0 r0 u hu false hin0
            have hg1_r : IsAffine (restrictHyperplane g1 u false) := by
              have heq : g1 = (fun x => xor cA1 (xorSum n (fun i => l1 i && x i)) &&
                                        xor cB1 (xorSum n (fun i => r1 i && x i))) :=
                funext (fun x => by dsimp [g1]; rw [hA1 x, hB1 x])
              rw [heq]; exact isAffine_restrict_rank2 cA1 cB1 l1 r1 u hu false hin1
            have hQ1_r : IsAffine (restrictHyperplane Q1 u false) :=
              isAffine_xor (isAffine_comp_affineMap _ ⟨cA2, a2, hA2⟩)
                (isAffine_xor (isAffine_and_const p0 hg0_r) (isAffine_and_const p1 hg1_r))
            have hQ2_r : IsAffine (restrictHyperplane Q2 u false) :=
              isAffine_xor (isAffine_comp_affineMap _ ⟨cB2, b2, hB2⟩)
                (isAffine_xor (isAffine_and_const q0 hg0_r) (isAffine_and_const q1 hg1_r))
            obtain ⟨Qf, hQf⟩ := isQuad_xor (isQuad_of_isAffine (isAffine_comp_affineMap _ hAout))
              (isQuad_xor (isQuad_and_const o0 (isQuad_of_isAffine hg0_r))
                (isQuad_xor (isQuad_and_const o1 (isQuad_of_isAffine hg1_r))
                  (isQuad_affine_mul hQ1_r hQ2_r)))
            exact ⟨Qf, fun x => (hf _).trans (hQf x)⟩

/-- Universal All-`n` `MC ≤ 3` Cubic Divisibility (Theorem 16B.1, all `n : Nat` including `n = 0`):
    Every degree-`≤ 3` Boolean function computable with 3 AND gates is either already quadratic
    or drops to degree `≤ 2` on both parallel hyperplanes `{u · x = false}` and `{u · x = true}`
    for some nonzero linear form `u`. -/
theorem universal_mc3_cubic_divisibility_or_quad {n : Nat} {f : BitString n → Bool}
    (hdeg : IsDegLe3 f) (hMC : HasMC (fun _ : Fin 1 => f) 3) :
    IsQuad f ∨ ∃ u : BitString n, (∃ i : Fin n, u i = true) ∧
      ∀ b : Bool, IsQuad (restrictHyperplane f u b) := by
  obtain ⟨C, hC⟩ := hMC
  let out := C.outputs ⟨0, by omega⟩
  let o0 := out.oGate ⟨0, by omega⟩
  let o1 := out.oGate ⟨1, by omega⟩
  let o2 := out.oGate ⟨2, by omega⟩
  let Aout : BitString n → Bool := fun x => xor out.oConst (xorSum n (fun i => out.oIn i && x i))
  have hAout : IsAffine Aout := ⟨out.oConst, out.oIn, fun _ => rfl⟩
  let G0 := C.gates ⟨0, by omega⟩
  let G1 := C.gates ⟨1, by omega⟩
  let G2 := C.gates ⟨2, by omega⟩
  let g0 : BitString n → Bool := fun x => evalGates C x ⟨0, by omega⟩
  let g1 : BitString n → Bool := fun x => evalGates C x ⟨1, by omega⟩
  let g2 : BitString n → Bool := fun x => evalGates C x ⟨2, by omega⟩
  let L0 : BitString n → Bool := fun x => xor G0.lConst (xorSum n (fun i => G0.lIn i && x i))
  let R0 : BitString n → Bool := fun x => xor G0.rConst (xorSum n (fun i => G0.rIn i && x i))
  let A1 : BitString n → Bool := fun x => xor G1.lConst (xorSum n (fun i => G1.lIn i && x i))
  let B1 : BitString n → Bool := fun x => xor G1.rConst (xorSum n (fun i => G1.rIn i && x i))
  let A2 : BitString n → Bool := fun x => xor G2.lConst (xorSum n (fun i => G2.lIn i && x i))
  let B2 : BitString n → Bool := fun x => xor G2.rConst (xorSum n (fun i => G2.rIn i && x i))
  let a10 := G1.lPrev ⟨0, by decide⟩
  let b10 := G1.rPrev ⟨0, by decide⟩
  let p0 := G2.lPrev ⟨0, by decide⟩
  let p1 := G2.lPrev ⟨1, by decide⟩
  let q0 := G2.rPrev ⟨0, by decide⟩
  let q1 := G2.rPrev ⟨1, by decide⟩
  have hg0_eq : ∀ x, g0 x = (L0 x && R0 x) := fun x => evalGates_zero C x
  have hg1_eq : ∀ x, g1 x = (xor (A1 x) (a10 && g0 x) && xor (B1 x) (b10 && g0 x)) := by
    intro x
    change evalGates C x ⟨1, by omega⟩ = _
    rw [evalGates_eq C x ⟨1, by omega⟩]
    unfold evalGateLhs evalGateRhs
    simp only [xorSum, bool_false_xor]
    dsimp only [A1, B1, G1, a10, b10, g0]
    rw [← bool_xor_assoc, ← bool_xor_assoc]
  have hg2_eq : ∀ x, g2 x = (xor (A2 x) (xor (p0 && g0 x) (p1 && g1 x)) &&
                             xor (B2 x) (xor (q0 && g0 x) (q1 && g1 x))) := by
    intro x
    change evalGates C x ⟨2, by omega⟩ = _
    rw [evalGates_eq C x ⟨2, by omega⟩]
    unfold evalGateLhs evalGateRhs
    simp only [xorSum, bool_false_xor]
    dsimp only [A2, B2, G2, p0, p1, q0, q1, g0, g1]
    congr 1
    · rw [← bool_xor_assoc]
    · rw [← bool_xor_assoc]
  have hf_eq : ∀ x, f x = xor (Aout x) (xor (o0 && g0 x) (xor (o1 && g1 x) (o2 && g2 x))) := by
    intro x
    have hCx : evalCircuit C x ⟨0, by omega⟩ = f x := hC x ⟨0, by omega⟩
    rw [← hCx]
    unfold evalCircuit
    simp only [xorSum, bool_false_xor]
    dsimp only [Aout, out, o0, o1, o2, g0, g1, g2]
    generalize out.oConst = oc; generalize xorSum n (fun i => out.oIn i && x i) = ol
    generalize (o0 && evalGates C x ⟨0, by omega⟩) = t0
    generalize (o1 && evalGates C x ⟨1, by omega⟩) = t1
    generalize (o2 && evalGates C x ⟨2, by omega⟩) = t2
    cases oc <;> cases ol <;> cases t0 <;> cases t1 <;> cases t2 <;> rfl
  -- Step 1: If o2 = false, drop gate 2 => HasMC f 2!
  cases ho2 : o2
  · have hmc2 : HasMC (fun _ : Fin 1 => f) 2 := by
      let C2 : BoolCircuit n 1 2 := {
        gates := fun j => C.gates ⟨j.val, by omega⟩
        outputs := fun _ => {
          oConst := out.oConst
          oIn := out.oIn
          oGate := fun j => out.oGate ⟨j.val, by omega⟩
        }
      }
      have hg0_2 : ∀ x, evalGates C2 x ⟨0, by omega⟩ = g0 x := fun x => by
        rw [evalGates_zero C2 x, hg0_eq x]
      have hg1_2 : ∀ x, evalGates C2 x ⟨1, by omega⟩ = g1 x := fun x => by
        rw [evalGates_eq C2 x ⟨1, by omega⟩, hg1_eq x]
        unfold evalGateLhs evalGateRhs
        simp only [xorSum, bool_false_xor, hg0_2 x]
        dsimp only [C2, A1, B1, G1, a10, b10]
        rw [← bool_xor_assoc, ← bool_xor_assoc]
      refine ⟨C2, fun x r => ?_⟩
      have hr : r = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hr
      dsimp only
      rw [hf_eq x, ho2, bool_false_and, bool_xor_false]
      unfold evalCircuit
      simp only [C2, xorSum, bool_false_xor, hg0_2 x, hg1_2 x]
      dsimp only [Aout, out, o0, o1]
      generalize out.oConst = oc; generalize xorSum n (fun i => out.oIn i && x i) = ol
      generalize (o0 && g0 x) = t0; generalize (o1 && g1 x) = t1
      cases oc <;> cases ol <;> cases t0 <;> cases t1 <;> rfl
    exact mc2_cubic_divisibility_or_quad hdeg hmc2
  -- Step 2: o2 = true. Check whether g0 is degenerate (affine) => elim_gate0_of_affine => HasMC f 2!
  · by_cases hg0_dep : G0.lIn = (fun _ => false) ∨ G0.rIn = (fun _ => false) ∨ G0.lIn = G0.rIn
    · have hg0_aff : IsAffine g0 := by
        have heq : g0 = (fun x => L0 x && R0 x) := funext hg0_eq
        rw [heq]; exact affine_of_gate0_dep G0.lConst G0.rConst G0.lIn G0.rIn hg0_dep
      obtain ⟨C2, hC2⟩ := elim_gate0_of_affine C hg0_aff
      exact mc2_cubic_divisibility_or_quad hdeg ⟨C2, fun x r => (hC2 x r).trans (hC x r)⟩
    -- Step 3: Split on whether g1 reads g0 (a10 || b10).
    · by_cases hg1_d1 : a10 = false ∧ b10 = false
      · -- Major Case 1: g1 does not read g0
        apply mc3_depth1_g1_cubic_divisibility_or_quad hdeg Aout L0 R0 A1 B1 A2 B2 hAout
          G0.lConst G0.rConst G1.lConst G1.rConst G2.lConst G2.rConst
          G0.lIn G0.rIn G1.lIn G1.rIn G2.lIn G2.rIn
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          o0 o1 p0 p1 q0 q1
        intro x
        simp only [hf_eq x, ho2, bool_true_and, hg2_eq x, hg1_eq x, hg1_d1.1, hg1_d1.2,
            bool_false_and, bool_xor_false, hg0_eq x]
      · -- Major Case 2: g1 reads g0! Write g1 = (M1 ⊕ g0) && N1 = (M1 && N1) ⊕ (g0 && N1)!
        let cM1 : Bool := if a10 then G1.lConst else G1.rConst
        let m1 : Fin n → Bool := if a10 then G1.lIn else G1.rIn
        let cN1 : Bool :=
          if a10 then (if b10 then xor true (xor G1.lConst G1.rConst) else G1.rConst)
          else G1.lConst
        let n1 : Fin n → Bool :=
          if a10 then (if b10 then fun i => xor (G1.lIn i) (G1.rIn i) else G1.rIn)
          else G1.lIn
        let M1 : BitString n → Bool := fun x => xor cM1 (xorSum n (fun i => m1 i && x i))
        let N1 : BitString n → Bool := fun x => xor cN1 (xorSum n (fun i => n1 i && x i))
        have hM1_aff : IsAffine M1 := ⟨cM1, m1, fun _ => rfl⟩
        have hN1_aff : IsAffine N1 := ⟨cN1, n1, fun _ => rfl⟩
        have hg1_mn : ∀ x, g1 x = (xor (M1 x) (g0 x) && N1 x) := by
          intro x
          rw [hg1_eq x]
          cases ha : a10 <;> cases hb : b10
          · exact absurd ⟨ha, hb⟩ hg1_d1
          · dsimp only [M1, N1, cM1, m1, cN1, n1]
            simp only [ha, Bool.false_eq_true, ↓reduceIte]
            change (xor (A1 x) false && xor (B1 x) (g0 x)) = (xor (B1 x) (g0 x) && A1 x)
            rw [bool_xor_false, bool_and_comm]
          · dsimp only [M1, N1, cM1, m1, cN1, n1]
            simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]
            change (xor (A1 x) (g0 x) && xor (B1 x) false) = (xor (A1 x) (g0 x) && B1 x)
            rw [bool_xor_false]
          · dsimp only [M1, N1, cM1, m1, cN1, n1]
            simp only [ha, hb, ↓reduceIte]
            have hsum : xorSum n (fun i => xor (G1.lIn i) (G1.rIn i) && x i) =
                xor (xorSum n (fun i => G1.lIn i && x i)) (xorSum n (fun i => G1.rIn i && x i)) := by
              rw [← xorSum_xor]; apply xorSum_congr; intro i; exact bool_and_xor_right _ _ _
            rw [hsum]
            change (xor (A1 x) (g0 x) && xor (B1 x) (g0 x)) =
              (xor (A1 x) (g0 x) &&
               xor (xor true (xor G1.lConst G1.rConst))
                   (xor (xorSum n (fun i => G1.lIn i && x i)) (xorSum n (fun i => G1.rIn i && x i))))
            have hN1x : xor (xor true (xor G1.lConst G1.rConst))
                (xor (xorSum n (fun i => G1.lIn i && x i)) (xorSum n (fun i => G1.rIn i && x i))) =
                xor true (xor (A1 x) (B1 x)) := by
              dsimp only [A1, B1]
              generalize G1.lConst = x1; generalize G1.rConst = x2
              generalize xorSum n (fun i => G1.lIn i && x i) = y1
              generalize xorSum n (fun i => G1.rIn i && x i) = y2
              cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
            rw [hN1x]
            generalize A1 x = u; generalize B1 x = v; generalize g0 x = g
            cases u <;> cases v <;> cases g <;> rfl
        -- Subbranch 2a: n1 ∈ span(l0, r0) => g0 && N1 = k && g0 => reduces directly to Major Case 1!
        by_cases hn1_span : n1 = (fun _ => false) ∨ n1 = G0.lIn ∨ n1 = G0.rIn ∨
            n1 = (fun i => xor (G0.lIn i) (G0.rIn i))
        · have hex_k : ∃ k : Bool, ∀ x, (g0 x && N1 x) = (k && g0 x) := by
            rcases hn1_span with h | h | h | h
            · refine ⟨cN1, fun x => ?_⟩
              dsimp only [N1]; rw [h]
              have hs : xorSum n (fun i => false && x i) = false :=
                Eq.trans (xorSum_congr (fun _ => rfl)) (xorSum_zero n)
              rw [hs, bool_xor_false, bool_and_comm]
            · refine ⟨xor (xor cN1 G0.lConst) true, fun x => ?_⟩
              rw [hg0_eq x]; dsimp only [N1, L0]; rw [h]
              generalize xorSum n (fun i => G0.lIn i && x i) = s; generalize R0 x = r
              cases cN1 <;> cases G0.lConst <;> cases s <;> cases r <;> rfl
            · refine ⟨xor (xor cN1 G0.rConst) true, fun x => ?_⟩
              rw [hg0_eq x]; dsimp only [N1, R0]; rw [h]
              generalize xorSum n (fun i => G0.rIn i && x i) = s; generalize L0 x = l
              cases cN1 <;> cases G0.rConst <;> cases s <;> cases l <;> rfl
            · refine ⟨xor cN1 (xor G0.lConst G0.rConst), fun x => ?_⟩
              rw [hg0_eq x]; dsimp only [N1, L0, R0]; rw [h]
              have hs : xorSum n (fun i => xor (G0.lIn i) (G0.rIn i) && x i) =
                  xor (xorSum n (fun i => G0.lIn i && x i)) (xorSum n (fun i => G0.rIn i && x i)) := by
                rw [← xorSum_xor]; apply xorSum_congr; intro i; exact bool_and_xor_right _ _ _
              rw [hs]
              generalize xorSum n (fun i => G0.lIn i && x i) = s1
              generalize xorSum n (fun i => G0.rIn i && x i) = s2
              cases cN1 <;> cases G0.lConst <;> cases G0.rConst <;> cases s1 <;> cases s2 <;> rfl
          obtain ⟨k, hk⟩ := hex_k
          have hg1_red : ∀ x, g1 x = xor (M1 x && N1 x) (k && g0 x) := fun x => by
            rw [hg1_mn x, bool_and_xor_right, hk x]
          apply mc3_depth1_g1_cubic_divisibility_or_quad hdeg Aout L0 R0 M1 N1 A2 B2 hAout
            G0.lConst G0.rConst cM1 cN1 G2.lConst G2.rConst
            G0.lIn G0.rIn m1 n1 G2.lIn G2.rIn
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (xor o0 (o1 && k)) o1 (xor p0 (p1 && k)) p1 (xor q0 (q1 && k)) q1
          intro x
          rw [hf_eq x, ho2, bool_true_and, hg2_eq x, hg1_red x, hg0_eq x]
          generalize Aout x = ao; generalize (L0 x && R0 x) = g0v
          generalize (M1 x && N1 x) = g1v; generalize A2 x = a2v; generalize B2 x = b2v
          cases ao <;> cases g0v <;> cases g1v <;> cases a2v <;> cases b2v <;>
            cases o0 <;> cases o1 <;> cases p0 <;> cases p1 <;> cases q0 <;> cases q1 <;> cases k <;> rfl
        -- Subbranch 2b: {l0, r0, n1} are linearly independent!
        · have hl0_ne : G0.lIn ≠ (fun _ => false) := fun h => hg0_dep (Or.inl h)
          have hl0_ex : ∃ i, G0.lIn i = true := exists_true_of_ne_zero hl0_ne
          -- Subcase 2B: g2 omits g1 (p1 = false ∧ q1 = false) => kill g0 on L0 = false!
          by_cases hg2_no1 : p1 = false ∧ q1 = false
          · right
            refine ⟨G0.lIn, hl0_ex, restrictHyperplane_shift_isQuad (b0 := G0.lConst) hdeg hl0_ex ?_⟩
            have hg0_zero : ∀ x, restrictHyperplane g0 G0.lIn G0.lConst x = false := by
              intro x; unfold restrictHyperplane; rw [hg0_eq]; dsimp only [L0]
              rw [hyperplaneProjMap_dot_eq G0.lIn G0.lConst hl0_ex x, bool_xor_self, bool_false_and]
            have hq : IsQuad (restrictHyperplane
                (fun z => xor (Aout z) (xor (o1 && (M1 z && N1 z)) (A2 z && B2 z))) G0.lIn G0.lConst) :=
              isQuad_comp_affineMap (hyperplaneProjMap G0.lIn G0.lConst)
                (isQuad_xor (isQuad_of_isAffine hAout)
                  (isQuad_xor (isQuad_and_const o1 (isQuad_affine_mul hM1_aff hN1_aff))
                    (isQuad_affine_mul ⟨G2.lConst, G2.lIn, fun _ => rfl⟩
                                       ⟨G2.rConst, G2.rIn, fun _ => rfl⟩)))
            obtain ⟨Qf, hQf⟩ := hq
            refine ⟨Qf, fun x => ?_⟩
            unfold restrictHyperplane
            rw [hf_eq, ho2, bool_true_and, hg2_eq, hg1_mn, hg2_no1.1, hg2_no1.2]
            have h0 : g0 (evalAffine (hyperplaneProjMap G0.lIn G0.lConst) x) = false := hg0_zero x
            rw [h0]
            simp only [bool_and_false, bool_false_and, bool_xor_false, bool_false_xor]
            exact hQf x
          -- Subcase 2C: g2 reads g1 (p1 = true ∨ q1 = true)!
          · -- Write g2 = (U && V) ⊕ (g1 && W) where W = LW ⊕ (w0 && g0).
            let w0 : Bool :=
              if p1 then (if q1 then xor p0 q0 else q0) else p0
            let cW : Bool :=
              if p1 then (if q1 then xor true (xor G2.lConst G2.rConst) else G2.rConst) else G2.lConst
            let lW : Fin n → Bool :=
              if p1 then (if q1 then fun i => xor (G2.lIn i) (G2.rIn i) else G2.rIn) else G2.lIn
            let LW : BitString n → Bool := fun x => xor cW (xorSum n (fun i => lW i && x i))
            have hLW_aff : IsAffine LW := ⟨cW, lW, fun _ => rfl⟩
            let U : BitString n → Bool := fun x => xor (A2 x) (p0 && g0 x)
            let V : BitString n → Bool := fun x => xor (B2 x) (q0 && g0 x)
            let W : BitString n → Bool := fun x => xor (LW x) (w0 && g0 x)
            have hLW_cases :
                (p1 = true ∧ q1 = false → ∀ x, LW x = B2 x) ∧
                (p1 = false ∧ q1 = true → ∀ x, LW x = A2 x) ∧
                (p1 = true ∧ q1 = true → ∀ x, LW x = xor true (xor (A2 x) (B2 x))) := by
              refine ⟨?_, ?_, ?_⟩
              · rintro ⟨hp1, hq1⟩ x; dsimp only [LW, cW, lW]; simp [hp1, hq1, B2]
              · rintro ⟨hp1, _⟩ x; dsimp only [LW, cW, lW]; simp [hp1, A2]
              · rintro ⟨hp1, hq1⟩ x; dsimp only [LW, cW, lW, A2, B2]; simp only [hp1, hq1, ↓reduceIte]
                have hs : xorSum n (fun i => xor (G2.lIn i) (G2.rIn i) && x i) =
                    xor (xorSum n (fun i => G2.lIn i && x i)) (xorSum n (fun i => G2.rIn i && x i)) := by
                  rw [← xorSum_xor]; apply xorSum_congr; intro i; exact bool_and_xor_right _ _ _
                rw [hs]
                generalize G2.lConst = x1; generalize G2.rConst = x2
                generalize xorSum n (fun i => G2.lIn i && x i) = y1
                generalize xorSum n (fun i => G2.rIn i && x i) = y2
                cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
            have hg2_decomp : ∀ x, g2 x = xor (U x && V x) (g1 x && W x) := by
              intro x
              rw [hg2_eq x]
              cases hp1 : p1 <;> cases hq1 : q1
              · exact absurd ⟨hp1, hq1⟩ hg2_no1
              · have hlw := hLW_cases.2.1 ⟨hp1, hq1⟩ x
                dsimp only [U, V, W, w0]; rw [hp1, hq1, hlw]
                generalize A2 x = a; generalize B2 x = b; generalize g0 x = g; generalize g1 x = h
                cases a <;> cases b <;> cases g <;> cases h <;> cases p0 <;> cases q0 <;> rfl
              · have hlw := hLW_cases.1 ⟨hp1, hq1⟩ x
                dsimp only [U, V, W, w0]; rw [hp1, hq1, hlw]
                generalize A2 x = a; generalize B2 x = b; generalize g0 x = g; generalize g1 x = h
                cases a <;> cases b <;> cases g <;> cases h <;> cases p0 <;> cases q0 <;> rfl
              · have hlw := hLW_cases.2.2 ⟨hp1, hq1⟩ x
                dsimp only [U, V, W, w0]; rw [hp1, hq1, hlw]
                generalize A2 x = a; generalize B2 x = b; generalize g0 x = g; generalize g1 x = h
                cases a <;> cases b <;> cases g <;> cases h <;> cases p0 <;> cases q0 <;> rfl
            -- Prove U && V has degree ≤ 3!
            have hUV_deg : IsDegLe3 (fun x => U x && V x) := by
              have hA2_aff : IsAffine A2 := ⟨G2.lConst, G2.lIn, fun _ => rfl⟩
              have hB2_aff : IsAffine B2 := ⟨G2.rConst, G2.rIn, fun _ => rfl⟩
              have hL0_aff : IsAffine L0 := ⟨G0.lConst, G0.lIn, fun _ => rfl⟩
              have hR0_aff : IsAffine R0 := ⟨G0.rConst, G0.rIn, fun _ => rfl⟩
              cases hp0 : p0 <;> cases hq0 : q0
              · refine isDegLe3_congr (fun x => ?_) (isDegLe3_of_isQuad (isQuad_affine_mul hA2_aff hB2_aff))
                dsimp only [U, V]; rw [hp0, hq0]; simp
              · refine isDegLe3_congr (fun x => ?_)
                  (isDegLe3_xor (isDegLe3_of_isQuad (isQuad_affine_mul hA2_aff hB2_aff))
                    (isDegLe3_mul_three_affines hL0_aff hR0_aff hA2_aff))
                dsimp only [U, V]; rw [hp0, hq0, hg0_eq x]
                generalize A2 x = a; generalize B2 x = b; generalize (L0 x && R0 x) = g
                cases a <;> cases b <;> cases g <;> rfl
              · refine isDegLe3_congr (fun x => ?_)
                  (isDegLe3_xor (isDegLe3_of_isQuad (isQuad_affine_mul hA2_aff hB2_aff))
                    (isDegLe3_mul_three_affines hL0_aff hR0_aff hB2_aff))
                dsimp only [U, V]; rw [hp0, hq0, hg0_eq x]
                generalize A2 x = a; generalize B2 x = b; generalize (L0 x && R0 x) = g
                cases a <;> cases b <;> cases g <;> rfl
              · refine isDegLe3_congr (fun x => ?_)
                  (isDegLe3_xor (isDegLe3_of_isQuad (isQuad_affine_mul hA2_aff hB2_aff))
                    (isDegLe3_mul_three_affines hL0_aff hR0_aff
                      (isAffine_xor (isAffine_const true) (isAffine_xor hA2_aff hB2_aff))))
                dsimp only [U, V]; rw [hp0, hq0, hg0_eq x]
                generalize A2 x = a; generalize B2 x = b; generalize (L0 x && R0 x) = g
                cases a <;> cases b <;> cases g <;> rfl
            -- Expand g1 && W = (M1 && N1 && LW) ⊕ (g0 && N1 && LW_eff)
            let cWeff : Bool := if w0 then xor true (xor cM1 cW) else cW
            let lWeff : Fin n → Bool := if w0 then (fun i => xor (m1 i) (lW i)) else lW
            let LWeff : BitString n → Bool := fun x => xor cWeff (xorSum n (fun i => lWeff i && x i))
            have hLWeff_eq : ∀ x, LWeff x = if w0 then xor true (xor (M1 x) (LW x)) else LW x := by
              intro x
              cases hw0 : w0
              · dsimp only [LWeff, cWeff, lWeff, LW]; simp [hw0]
              · dsimp only [LWeff, cWeff, lWeff, M1, LW]; simp only [hw0, ↓reduceIte]
                have hs : xorSum n (fun i => xor (m1 i) (lW i) && x i) =
                    xor (xorSum n (fun i => m1 i && x i)) (xorSum n (fun i => lW i && x i)) := by
                  rw [← xorSum_xor]; apply xorSum_congr; intro i; exact bool_and_xor_right _ _ _
                rw [hs]
                generalize cM1 = a; generalize cW = b
                generalize xorSum n (fun i => m1 i && x i) = y1
                generalize xorSum n (fun i => lW i && x i) = y2
                cases a <;> cases b <;> cases y1 <;> cases y2 <;> rfl
            have hg1W_eq : ∀ x, (g1 x && W x) =
                xor ((M1 x && N1 x) && LW x) ((g0 x && N1 x) && LWeff x) := by
              intro x
              rw [hg1_mn x, hLWeff_eq x]
              dsimp only [W]
              generalize M1 x = m; generalize N1 x = nv; generalize LW x = lw; generalize g0 x = g
              cases w0 <;> cases m <;> cases nv <;> cases lw <;> cases g <;> rfl
            -- Deduce IsDegLe3 (g0 && N1 && LWeff) from IsDegLe3 f!
            have hg0_quad : IsQuad g0 := by
              obtain ⟨Q, hQ⟩ := isQuad_affine_mul ⟨G0.lConst, G0.lIn, fun _ => rfl⟩ ⟨G0.rConst, G0.rIn, fun _ => rfl⟩
              exact ⟨Q, fun x => (hg0_eq x).trans (hQ x)⟩
            have hg1_deg : IsDegLe3 g1 := by
              have hL0_aff : IsAffine L0 := ⟨G0.lConst, G0.lIn, fun _ => rfl⟩
              have hR0_aff : IsAffine R0 := ⟨G0.rConst, G0.rIn, fun _ => rfl⟩
              refine isDegLe3_congr (f := fun x => xor (M1 x && N1 x) ((L0 x && R0 x) && N1 x))
                (fun x => by
                  dsimp only
                  rw [hg1_mn x, bool_and_xor_right (M1 x) (g0 x) (N1 x), hg0_eq x])
                (isDegLe3_xor (isDegLe3_of_isQuad (isQuad_affine_mul hM1_aff hN1_aff))
                  (isDegLe3_mul_three_affines hL0_aff hR0_aff hN1_aff))
            have h4prod_deg : IsDegLe3 (fun x => (L0 x && R0 x) && (N1 x && LWeff x)) := by
              have hEq : ∀ x, ((L0 x && R0 x) && (N1 x && LWeff x)) =
                  xor (f x) (xor (Aout x) (xor (o0 && g0 x)
                    (xor (o1 && g1 x) (xor (U x && V x) ((M1 x && N1 x) && LW x))))) := by
                intro x
                rw [hf_eq x, ho2, bool_true_and, hg2_decomp x, hg1W_eq x, hg0_eq x]
                generalize Aout x = a; generalize (o0 && (L0 x && R0 x)) = b
                generalize (o1 && g1 x) = c; generalize (U x && V x) = d
                generalize ((M1 x && N1 x) && LW x) = e
                generalize L0 x = l0v; generalize R0 x = r0v; generalize N1 x = n1v; generalize LWeff x = wev
                cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
                  cases l0v <;> cases r0v <;> cases n1v <;> cases wev <;> rfl
              exact isDegLe3_congr (fun x => (hEq x).symm)
                (isDegLe3_xor hdeg
                  (isDegLe3_xor (isDegLe3_of_isAffine hAout)
                    (isDegLe3_xor (isDegLe3_and_const o0 (isDegLe3_of_isQuad hg0_quad))
                      (isDegLe3_xor (isDegLe3_and_const o1 hg1_deg)
                        (isDegLe3_xor hUV_deg (isDegLe3_mul_three_affines hM1_aff hN1_aff hLW_aff))))))
            -- Apply det4_zero_implies_linDep!
            have hdet0 : ∀ a b c d : Fin n, wedge4 (wedge2 G0.lIn G0.rIn) (wedge2 n1 lWeff) a b c d = false := by
              intro a b c d
              have h4 := h4prod_deg a b c d (zeroBit n)
              rw [four_affine_mul_fourth_deriv_eq_det4 G0.lConst G0.rConst cN1 cWeff
                    G0.lIn G0.rIn n1 lWeff a b c d (zeroBit n)] at h4
              exact h4
            obtain ⟨α, β, γ, δ, hne4, hlin4⟩ := det4_zero_implies_linDep G0.lIn G0.rIn n1 lWeff hdet0
            -- Prove δ = true (since {l0, r0, n1} are linearly independent!)
            have hδ : δ = true := by
              cases hdv : δ
              · exfalso
                have h3 : ∀ i, xor (xor (α && G0.lIn i) (β && G0.rIn i)) (γ && n1 i) = false := by
                  intro i; have hi := hlin4 i; rw [hdv] at hi; simpa using hi
                cases hγ : γ
                · cases hα : α <;> cases hβ : β
                  · rw [hα, hβ, hγ, hdv] at hne4; cases hne4
                  · apply hg0_dep; right; left; funext i
                    have hi := h3 i; rw [hα, hβ, hγ] at hi; simpa using hi
                  · apply hg0_dep; left; funext i
                    have hi := h3 i; rw [hα, hβ, hγ] at hi; simpa using hi
                  · apply hg0_dep; right; right; funext i
                    have hi := h3 i; rw [hα, hβ, hγ] at hi
                    cases hl : G0.lIn i <;> cases hr : G0.rIn i <;> simp [hl, hr] at hi ⊢
                · apply hn1_span
                  cases hα : α <;> cases hβ : β
                  · left; funext i; have hi := h3 i; rw [hα, hβ, hγ] at hi; simpa using hi
                  · right; right; left; funext i; have hi := h3 i; rw [hα, hβ, hγ] at hi
                    cases hr : G0.rIn i <;> cases hn : n1 i <;> simp [hr, hn] at hi ⊢
                  · right; left; funext i; have hi := h3 i; rw [hα, hβ, hγ] at hi
                    cases hl : G0.lIn i <;> cases hn : n1 i <;> simp [hl, hn] at hi ⊢
                  · right; right; right; funext i; have hi := h3 i; rw [hα, hβ, hγ] at hi
                    cases hl : G0.lIn i <;> cases hr : G0.rIn i <;> cases hn : n1 i <;> simp [hl, hr, hn] at hi ⊢
              · rfl
            have hlWeff_eq : ∀ i, lWeff i = xor (xor (α && G0.lIn i) (β && G0.rIn i)) (γ && n1 i) := by
              intro i
              have hi := hlin4 i
              rw [hδ, bool_true_and] at hi
              generalize xor (α && G0.lIn i) (β && G0.rIn i) = X at hi ⊢
              generalize (γ && n1 i) = Y at hi ⊢
              generalize lWeff i = Z at hi ⊢
              cases X <;> cases Y <;> cases Z <;> simp at hi ⊢
            -- Split on w0 = false vs w0 = true!
            cases hw0 : w0
            · -- CASE w0 = false!
              have hlW_eq : ∀ i, lW i = xor (xor (α && G0.lIn i) (β && G0.rIn i)) (γ && n1 i) := by
                intro i; have hi := hlWeff_eq i; dsimp only [lWeff] at hi; rw [hw0] at hi; exact hi
              have hUV_w0 : ∃ cUV : Bool, ∀ x, (U x && V x) = xor (A2 x && B2 x) (cUV && (g0 x && LW x)) := by
                cases hp1 : p1 <;> cases hq1 : q1
                · exact absurd ⟨hp1, hq1⟩ hg2_no1
                · have hp0f : p0 = false := by dsimp [w0] at hw0; rw [hp1, hq1] at hw0; exact hw0
                  have hlw := hLW_cases.2.1 ⟨hp1, hq1⟩
                  refine ⟨q0, fun x => ?_⟩
                  dsimp only [U, V]; rw [hp0f, hlw x]
                  generalize A2 x = a; generalize B2 x = b; generalize g0 x = g
                  cases q0 <;> cases a <;> cases b <;> cases g <;> rfl
                · have hq0f : q0 = false := by dsimp [w0] at hw0; rw [hp1, hq1] at hw0; exact hw0
                  have hlw := hLW_cases.1 ⟨hp1, hq1⟩
                  refine ⟨p0, fun x => ?_⟩
                  dsimp only [U, V]; rw [hq0f, hlw x]
                  generalize A2 x = a; generalize B2 x = b; generalize g0 x = g
                  cases p0 <;> cases a <;> cases b <;> cases g <;> rfl
                · have hpq0 : p0 = q0 := by
                    dsimp only [w0] at hw0; rw [hp1, hq1] at hw0
                    simp only [↓reduceIte] at hw0
                    cases hp0 : p0 <;> cases hq0 : q0 <;> simp [hp0, hq0] at hw0 ⊢
                  have hlw := hLW_cases.2.2 ⟨hp1, hq1⟩
                  refine ⟨p0, fun x => ?_⟩
                  dsimp only [U, V]; rw [hpq0, hlw x]
                  generalize A2 x = a; generalize B2 x = b; generalize g0 x = g
                  cases q0 <;> cases a <;> cases b <;> cases g <;> rfl
              obtain ⟨cUV, hcUV⟩ := hUV_w0
              by_cases hlW0 : lW = (fun _ => false)
              · -- Subcase w0 = false, lW = 0 => LW = cW (const); kill g0 on L0 = false!
                right
                refine ⟨G0.lIn, hl0_ex, restrictHyperplane_shift_isQuad (b0 := G0.lConst) hdeg hl0_ex ?_⟩
                have hLW_c : ∀ x, LW x = cW := fun x => by
                  dsimp only [LW]; rw [hlW0]
                  have hs : xorSum n (fun i => false && x i) = false :=
                    Eq.trans (xorSum_congr (fun _ => rfl)) (xorSum_zero n)
                  rw [hs, bool_xor_false]
                have hg0_zero : ∀ x, restrictHyperplane g0 G0.lIn G0.lConst x = false := by
                  intro x; unfold restrictHyperplane; rw [hg0_eq]; dsimp only [L0]
                  rw [hyperplaneProjMap_dot_eq G0.lIn G0.lConst hl0_ex x, bool_xor_self, bool_false_and]
                have hq : IsQuad (restrictHyperplane
                    (fun z => xor (Aout z) (xor (xor o1 cW && (M1 z && N1 z)) (A2 z && B2 z)))
                    G0.lIn G0.lConst) :=
                  isQuad_comp_affineMap (hyperplaneProjMap G0.lIn G0.lConst)
                    (isQuad_xor (isQuad_of_isAffine hAout)
                      (isQuad_xor (isQuad_and_const (xor o1 cW) (isQuad_affine_mul hM1_aff hN1_aff))
                        (isQuad_affine_mul ⟨G2.lConst, G2.lIn, fun _ => rfl⟩
                                           ⟨G2.rConst, G2.rIn, fun _ => rfl⟩)))
                obtain ⟨Qf, hQf⟩ := hq
                refine ⟨Qf, fun x => ?_⟩
                unfold restrictHyperplane
                rw [hf_eq, ho2, bool_true_and, hg2_decomp, hcUV, hg1W_eq, hg1_mn, hLWeff_eq, hw0, hLW_c]
                have h0 : g0 (evalAffine (hyperplaneProjMap G0.lIn G0.lConst) x) = false := hg0_zero x
                rw [h0]
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hsimp : ∀ ao mv nv ab o1 cW o0 cUV : Bool,
                    xor ao (xor (o0 && false) (xor (o1 && (xor mv false && nv))
                      (xor (xor ab (cUV && (false && cW))) (xor ((mv && nv) && cW) ((false && nv) && cW))))) =
                    xor ao (xor (xor o1 cW && (mv && nv)) ab) := by decide
                rw [hsimp]
                exact hQf x
              · -- Subcase w0 = false, lW ≠ 0 => kill LW = 0 (lW · x = cW)!
                have hlW_ex : ∃ i, lW i = true := exists_true_of_ne_zero hlW0
                have hαβγ_ne : (α || β || γ) = true := by
                  cases hα : α <;> cases hβ : β <;> cases hγ : γ
                  · exfalso; apply hlW0; funext i; rw [hlW_eq i, hα, hβ, hγ]; rfl
                  all_goals rfl
                right
                refine ⟨lW, hlW_ex, restrictHyperplane_shift_isQuad (b0 := cW) hdeg hlW_ex ?_⟩
                let H := hyperplaneProjMap lW cW
                have hLW_zero : ∀ x, LW (evalAffine H x) = false := by
                  intro x; dsimp only [LW]; rw [hyperplaneProjMap_dot_eq lW cW hlW_ex x, bool_xor_self]
                have hdep : ∀ x, xor (α && L0 (evalAffine H x))
                    (xor (β && R0 (evalAffine H x)) (γ && N1 (evalAffine H x))) =
                    xor (xor (α && G0.lConst) (xor (β && G0.rConst) (γ && cN1))) cW := by
                  intro x
                  dsimp only [L0, R0, N1]
                  have hlin_sum : xor (xor (α && xorSum n (fun i => G0.lIn i && evalAffine H x i))
                                           (β && xorSum n (fun i => G0.rIn i && evalAffine H x i)))
                                      (γ && xorSum n (fun i => n1 i && evalAffine H x i)) = cW := by
                    rw [← xorSum_scale_left, ← xorSum_scale_left, ← xorSum_scale_left,
                        ← xorSum_xor, ← xorSum_xor]
                    refine Eq.trans (xorSum_congr ?_) (hyperplaneProjMap_dot_eq lW cW hlW_ex x)
                    intro i
                    rw [hlW_eq i, bool_and_xor_right, bool_and_xor_right]
                  rw [← hlin_sum, bool_and_xor_left, bool_and_xor_left, bool_and_xor_left]
                  generalize (α && G0.lConst) = a0; generalize (β && G0.rConst) = b0; generalize (γ && cN1) = c0
                  generalize (α && xorSum n (fun i => G0.lIn i && evalAffine H x i)) = a1
                  generalize (β && xorSum n (fun i => G0.rIn i && evalAffine H x i)) = b1
                  generalize (γ && xorSum n (fun i => n1 i && evalAffine H x i)) = c1
                  cases a0 <;> cases b0 <;> cases c0 <;> cases a1 <;> cases b1 <;> cases c1 <;> rfl
                have htriple_quad : IsQuad (fun x => (L0 (evalAffine H x) && R0 (evalAffine H x)) && N1 (evalAffine H x)) :=
                  isQuad_affine_mul_of_affine_dep
                    (isAffine_comp_affineMap H ⟨G0.lConst, G0.lIn, fun _ => rfl⟩)
                    (isAffine_comp_affineMap H ⟨G0.rConst, G0.rIn, fun _ => rfl⟩)
                    (isAffine_comp_affineMap H hN1_aff)
                    α β γ _ hαβγ_ne hdep
                have hg1_r_quad : IsQuad (restrictHyperplane g1 lW cW) := by
                  obtain ⟨Q, hQ⟩ := isQuad_xor
                    (isQuad_affine_mul (isAffine_comp_affineMap H hM1_aff) (isAffine_comp_affineMap H hN1_aff))
                    htriple_quad
                  refine ⟨Q, fun x => ?_⟩
                  unfold restrictHyperplane
                  rw [hg1_mn, bool_and_xor_right, hg0_eq]
                  exact hQ x
                have hf_r_quad : IsQuad (fun x =>
                    xor (Aout (evalAffine H x))
                        (xor (o0 && g0 (evalAffine H x))
                             (xor (o1 && restrictHyperplane g1 lW cW x)
                                  (A2 (evalAffine H x) && B2 (evalAffine H x))))) :=
                  isQuad_xor (isQuad_of_isAffine (isAffine_comp_affineMap H hAout))
                    (isQuad_xor (isQuad_and_const o0 (isQuad_comp_affineMap H hg0_quad))
                      (isQuad_xor (isQuad_and_const o1 hg1_r_quad)
                        (isQuad_affine_mul (isAffine_comp_affineMap H ⟨G2.lConst, G2.lIn, fun _ => rfl⟩)
                                           (isAffine_comp_affineMap H ⟨G2.rConst, G2.rIn, fun _ => rfl⟩))))
                obtain ⟨Qf, hQf⟩ := hf_r_quad
                refine ⟨Qf, fun x => ?_⟩
                unfold restrictHyperplane
                rw [hf_eq, ho2, bool_true_and, hg2_decomp, hcUV, hg1W_eq, hLWeff_eq, hw0, hLW_zero x]
                simp only [Bool.false_eq_true, ↓reduceIte, bool_and_false, bool_xor_false]
                exact hQf x
            · -- CASE w0 = true!
              have hlW_eq : ∀ i, lW i = xor (m1 i) (xor (xor (α && G0.lIn i) (β && G0.rIn i)) (γ && n1 i)) := by
                intro i
                have hi := hlWeff_eq i
                dsimp only [lWeff] at hi; rw [hw0] at hi
                simp only [↓reduceIte] at hi
                have h := congrArg (xor (m1 i)) hi
                rw [bool_xor_cancel_left] at h
                exact h
              -- Pick hyperplane u0 · x = b0 making g0 = false AND α l0 ⊕ β r0 constant!
              let u0 : BitString n :=
                if α || β then (fun i => xor (α && G0.lIn i) (β && G0.rIn i)) else G0.lIn
              let b0 : Bool :=
                if α then (if β then xor true (xor G0.lConst G0.rConst) else G0.lConst)
                else (if β then G0.rConst else G0.lConst)
              have hu0_ne : u0 ≠ (fun _ => false) := by
                cases hα : α <;> cases hβ : β
                · dsimp only [u0]; rw [hα, hβ]; exact hl0_ne
                · dsimp only [u0]; rw [hα, hβ]
                  intro hz; apply hg0_dep; right; left; funext i
                  have hi := congrFun hz i; simpa using hi
                · dsimp only [u0]; rw [hα, hβ]
                  intro hz; apply hg0_dep; left; funext i
                  have hi := congrFun hz i; simpa using hi
                · dsimp only [u0]; rw [hα, hβ]
                  intro hz; apply hg0_dep; right; right; funext i
                  have hi := congrFun hz i
                  cases hl : G0.lIn i <;> cases hr : G0.rIn i <;> simp [hl, hr] at hi ⊢
              have hu0_ex : ∃ i, u0 i = true := exists_true_of_ne_zero hu0_ne
              right
              refine ⟨u0, hu0_ex, restrictHyperplane_shift_isQuad (b0 := b0) hdeg hu0_ex ?_⟩
              let H := hyperplaneProjMap u0 b0
              have hdot0 : ∀ x, xorSum n (fun i => u0 i && evalAffine H x i) = b0 :=
                hyperplaneProjMap_dot_eq u0 b0 hu0_ex
              -- 1. Prove g0 vanishes identically on H!
              have hg0_zero : ∀ x, g0 (evalAffine H x) = false := by
                intro x
                rw [hg0_eq]; dsimp only [L0, R0]
                have hd := hdot0 x
                cases hα : α <;> cases hβ : β
                · dsimp only [u0, b0] at hd; rw [hα, hβ] at hd
                  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hd
                  rw [hd, bool_xor_self, bool_false_and]
                · dsimp only [u0, b0] at hd; rw [hα, hβ] at hd
                  simp only [Bool.false_or, ↓reduceIte, Bool.false_eq_true, bool_false_and, bool_true_and, bool_false_xor] at hd
                  rw [hd, bool_xor_self, bool_and_false]
                · dsimp only [u0, b0] at hd; rw [hα, hβ] at hd
                  simp only [Bool.true_or, ↓reduceIte, Bool.false_eq_true, bool_false_and, bool_true_and, bool_xor_false] at hd
                  rw [hd, bool_xor_self, bool_false_and]
                · dsimp only [u0, b0] at hd; rw [hα, hβ] at hd
                  simp only [Bool.true_or, ↓reduceIte, bool_true_and] at hd
                  have hsplit : xor (xorSum n (fun i => G0.lIn i && evalAffine H x i))
                                    (xorSum n (fun i => G0.rIn i && evalAffine H x i)) =
                      xor true (xor G0.lConst G0.rConst) := by
                    rw [← xorSum_xor]
                    refine Eq.trans (xorSum_congr (fun i => (bool_and_xor_right _ _ _).symm)) hd
                  generalize G0.lConst = c1 at hsplit ⊢; generalize G0.rConst = c2 at hsplit ⊢
                  generalize xorSum n (fun i => G0.lIn i && evalAffine H x i) = s1 at hsplit ⊢
                  generalize xorSum n (fun i => G0.rIn i && evalAffine H x i) = s2 at hsplit ⊢
                  cases c1 <;> cases c2 <;> cases s1 <;> cases s2 <;> simp at hsplit ⊢
              -- 2. Prove α l0 ⊕ β r0 is constant on H, so M1 ⊕ γ N1 ⊕ LW is constant on H!
              have hαβ_const : ∃ k0 : Bool, ∀ x,
                  xorSum n (fun i => xor (α && G0.lIn i) (β && G0.rIn i) && evalAffine H x i) = k0 := by
                cases hα : α <;> cases hβ : β
                · refine ⟨false, fun x => ?_⟩
                  refine Eq.trans (xorSum_congr (fun _ => rfl)) (xorSum_zero n)
                · refine ⟨b0, fun x => ?_⟩
                  have hd := hdot0 x; dsimp only [u0] at hd; rw [hα, hβ] at hd; exact hd
                · refine ⟨b0, fun x => ?_⟩
                  have hd := hdot0 x; dsimp only [u0] at hd; rw [hα, hβ] at hd; exact hd
                · refine ⟨b0, fun x => ?_⟩
                  have hd := hdot0 x; dsimp only [u0] at hd; rw [hα, hβ] at hd; exact hd
              obtain ⟨k0, hk0⟩ := hαβ_const
              have hdep_mnw : ∀ x,
                  xor (true && M1 (evalAffine H x))
                      (xor (γ && N1 (evalAffine H x)) (true && LW (evalAffine H x))) =
                  xor (xor cM1 (xor (γ && cN1) cW)) k0 := by
                intro x
                dsimp only [M1, N1, LW]
                have hlin_eq : xorSum n (fun i => lW i && evalAffine H x i) =
                    xor (xorSum n (fun i => m1 i && evalAffine H x i))
                        (xor k0 (γ && xorSum n (fun i => n1 i && evalAffine H x i))) := by
                  rw [← hk0 x, ← xorSum_scale_left, ← xorSum_xor, ← xorSum_xor]
                  apply xorSum_congr; intro i
                  rw [hlW_eq i, bool_and_xor_right, bool_and_xor_right]
                rw [hlin_eq, bool_true_and, bool_true_and, bool_and_xor_left]
                generalize xorSum n (fun i => m1 i && evalAffine H x i) = sm
                generalize (γ && xorSum n (fun i => n1 i && evalAffine H x i)) = sn
                cases cM1 <;> cases (γ && cN1) <;> cases cW <;> cases k0 <;> cases sm <;> cases sn <;> rfl
              have hmnw_quad : IsQuad (fun x => (M1 (evalAffine H x) && N1 (evalAffine H x)) && LW (evalAffine H x)) :=
                isQuad_affine_mul_of_affine_dep
                  (isAffine_comp_affineMap H hM1_aff)
                  (isAffine_comp_affineMap H hN1_aff)
                  (isAffine_comp_affineMap H hLW_aff)
                  true γ true _ rfl hdep_mnw
              have hf_r_quad : IsQuad (fun x =>
                  xor (Aout (evalAffine H x))
                      (xor (o1 && (M1 (evalAffine H x) && N1 (evalAffine H x)))
                           (xor (A2 (evalAffine H x) && B2 (evalAffine H x))
                                ((M1 (evalAffine H x) && N1 (evalAffine H x)) && LW (evalAffine H x))))) :=
                isQuad_xor (isQuad_of_isAffine (isAffine_comp_affineMap H hAout))
                  (isQuad_xor (isQuad_and_const o1
                      (isQuad_affine_mul (isAffine_comp_affineMap H hM1_aff) (isAffine_comp_affineMap H hN1_aff)))
                    (isQuad_xor (isQuad_affine_mul (isAffine_comp_affineMap H ⟨G2.lConst, G2.lIn, fun _ => rfl⟩)
                                                   (isAffine_comp_affineMap H ⟨G2.rConst, G2.rIn, fun _ => rfl⟩))
                      hmnw_quad))
              obtain ⟨Qf, hQf⟩ := hf_r_quad
              refine ⟨Qf, fun x => ?_⟩
              unfold restrictHyperplane
              rw [hf_eq, ho2, bool_true_and, hg2_decomp, hg1W_eq, hg1_mn]
              dsimp only [U, V]
              rw [hg0_zero x]
              simp only [bool_and_false, bool_false_and, bool_xor_false, bool_false_xor]
              exact hQf x

/-- Universal All-`n` (`1 ≤ n`) `MC ≤ 3` Cubic Divisibility (Theorem 16B.1):
    Every degree-`≤ 3` Boolean function on `n ≥ 1` bits computable with 3 AND gates drops to
    degree `≤ 2` (`IsQuad`) on both parallel hyperplanes `{u · x = false}` and `{u · x = true}`
    for some nonzero linear form `u`. -/
theorem universal_mc3_cubic_divisibility {n : Nat} (hn : 1 ≤ n) {f : BitString n → Bool}
    (hdeg : IsDegLe3 f) (hMC : HasMC (fun _ : Fin 1 => f) 3) :
    ∃ u : BitString n, (∃ i : Fin n, u i = true) ∧
      ∀ b : Bool, IsQuad (restrictHyperplane f u b) := by
  rcases universal_mc3_cubic_divisibility_or_quad hdeg hMC with hq | hex
  · refine ⟨unitBit ⟨0, hn⟩, ⟨⟨0, hn⟩, by simp [unitBit]⟩, fun b => ?_⟩
    exact isQuad_comp_affineMap (hyperplaneProjMap (unitBit ⟨0, hn⟩) b) hq
  · exact hex

/-- Universal Cubic Codimension Multiplicative Complexity Lower Bound (Corollary 16B.2):
    For ALL `n c : Nat` (`2 ≤ c`) and `f : BitString n → Bool`, if `IsDegLe3 f` and
    `HasCubicCodimGe f c`, then `¬ HasMC (fun _ : Fin 1 => f) (c + 1)`. -/
theorem mc_ge_cd3_add_two {n c : Nat} {f : BitString n → Bool}
    (hc : 2 ≤ c) (hdeg : IsDegLe3 f) (hcd : HasCubicCodimGe f c) :
    ¬ HasMC (fun _ : Fin 1 => f) (c + 1) := by
  induction c generalizing f with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        -- Base case c = 2: ¬ HasMC f 3
        intro hMC3
        rcases universal_mc3_cubic_divisibility_or_quad hdeg hMC3 with hq | ⟨u, hu, hqu⟩
        · exact hcd.1 hq
        · exact hcd.2 u false hu (hqu false)
      | succ m' =>
        -- Inductive step c = m' + 3: ¬ HasMC f (m' + 4)
        intro hMC
        rcases mc_first_gate_hyperplane_elim hMC with hless | ⟨u, _, hu_ne, _, _, helim⟩
        · exact ih (by omega) hdeg (hasCubicCodimGe_mono hcd) hless
        · have hu : ∃ i, u i = true := exists_true_of_ne_zero hu_ne
          have hMC_r : HasMC (fun _ : Fin 1 => restrictHyperplane f u false) (m' + 3) :=
            helim n (hyperplaneProjMap u false) false (Or.inl (hyperplaneProjMap_dot_eq u false hu))
          have hdeg_r : IsDegLe3 (restrictHyperplane f u false) :=
            isDegLe3_comp_affineMap (hyperplaneProjMap u false) hdeg
          have hcd_r : HasCubicCodimGe (restrictHyperplane f u false) (m' + 2) :=
            hcd.2 u false hu
          exact ih (by omega) hdeg_r hcd_r hMC_r

/-! ## Section 6: Concrete Kernel-Verified Applications (`Tr_6(x^13)`, `S6_circulant`, `Tr_7(x^7)`) -/

/-! ### 6.1 Universal Kernel-Witness Bridges for `HasCubicCodimGe` and Explicit ANFs -/

theorem hyperplaneProjMap_false_c {n : Nat} (u : BitString n) (i : Fin n) :
    (hyperplaneProjMap u false).c i = false := by
  unfold hyperplaneProjMap
  cases findMinFin n u with
  | none => rfl
  | some p => dsimp only; by_cases h : i = p <;> simp [h]

theorem hyperplaneProjMap_mulVec_fix_ker {n : Nat} (u v : BitString n)
    (hker : xorSum n (fun i => u i && v i) = false) :
    mulVec (hyperplaneProjMap u false).M v = v := by
  have h := hyperplaneProjMap_fix_ker u v hker
  funext i
  have hi := congrFun h i
  unfold evalAffine at hi
  rw [hyperplaneProjMap_false_c, bool_false_xor] at hi
  exact hi

theorem evalAffine_hyperplaneProjMap_false_zero {n : Nat} (u : BitString n) :
    evalAffine (hyperplaneProjMap u false) (zeroBit n) = zeroBit n := by
  apply hyperplaneProjMap_fix_ker
  refine Eq.trans (xorSum_congr (fun i => ?_)) (xorSum_zero n)
  unfold zeroBit; exact bool_and_false (u i)

theorem dirDeriv3_comp_affineMap {n' n : Nat} (T : AffineMap n' n) (f : BitString n → Bool)
    (v1 v2 v3 x : BitString n') :
    dirDeriv (dirDeriv (dirDeriv (fun y => f (evalAffine T y)) v3) v2) v1 x =
      dirDeriv (dirDeriv (dirDeriv f (mulVec T.M v3)) (mulVec T.M v2)) (mulVec T.M v1) (evalAffine T x) := by
  have h1 : ∀ z, dirDeriv (fun y => f (evalAffine T y)) v3 z =
      dirDeriv f (mulVec T.M v3) (evalAffine T z) := fun z => dirDeriv_comp_affineMap T f v3 z
  have h2 : ∀ z, dirDeriv (dirDeriv (fun y => f (evalAffine T y)) v3) v2 z =
      dirDeriv (dirDeriv f (mulVec T.M v3)) (mulVec T.M v2) (evalAffine T z) := by
    intro z
    rw [dirDeriv_congr h1 v2 z]
    exact dirDeriv_comp_affineMap T (dirDeriv f (mulVec T.M v3)) v2 z
  rw [dirDeriv_congr h2 v1 x]
  exact dirDeriv_comp_affineMap T (dirDeriv (dirDeriv f (mulVec T.M v3)) (mulVec T.M v2)) v1 x

theorem not_isQuad_of_dirDeriv3_true {n : Nat} {f : BitString n → Bool}
    {v1 v2 v3 x : BitString n}
    (h : dirDeriv (dirDeriv (dirDeriv f v3) v2) v1 x = true) :
    ¬ IsQuad f := by
  intro hq
  have hd2 : HasDirDegLe 2 f := (isQuad_iff_hasDirDegLe_2 f).mp hq
  have hzero : dirDeriv (dirDeriv (dirDeriv f v3) v2) v1 x = false := hd2 v3 v2 v1 x
  rw [h] at hzero
  cases hzero

theorem isQuad_xor_restrictHyperplane_false {n : Nat} {f : BitString n → Bool}
    (hf : IsDegLe3 f) {u : BitString n} (hu : ∃ i : Fin n, u i = true) (b : Bool) :
    IsQuad (fun x => xor (restrictHyperplane f u b x) (restrictHyperplane f u false x)) := by
  cases b with
  | false =>
    refine ⟨⟨false, fun _ => false, fun _ _ => false⟩, fun x => ?_⟩
    dsimp only
    rw [bool_xor_self]
    unfold evalQuad
    have h1 : xorSum n (fun i => false && x i) = false :=
      Eq.trans (xorSum_congr (fun _ => rfl)) (xorSum_zero n)
    have h2 : xorSum n (fun i => xorSum n (fun j => if i.val < j.val then false && (x i && x j) else false)) = false := by
      refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
      intro i; refine Eq.trans (xorSum_congr ?_) (xorSum_zero n); intro j; split <;> simp
    rw [h1, h2]; rfl
  | true =>
    cases hfind : findMinFin n u with
    | none =>
      exfalso; obtain ⟨i, hi⟩ := hu; rw [findMinFin_none hfind i] at hi; cases hi
    | some p =>
      have hdir2 : HasDirDegLe 2 (dirDeriv f (unitBit p)) :=
        ((isDegLe3_iff_hasDirDegLe_3 f).mp hf) (unitBit p)
      have hq_dir : IsQuad (dirDeriv f (unitBit p)) := (isQuad_iff_hasDirDegLe_2 _).mpr hdir2
      obtain ⟨Q, hQ⟩ := isQuad_comp_affineMap (hyperplaneProjMap u false) hq_dir
      refine ⟨Q, fun x => ?_⟩
      dsimp only
      rw [← hQ x]
      unfold restrictHyperplane dirDeriv
      rw [hyperplaneProjMap_shift u hfind x]

theorem hasCubicCodimGe_2_of_ker_witness {n : Nat} (hn : 1 ≤ n) {f : BitString n → Bool}
    (hf : IsDegLe3 f)
    (hw : ∀ u : BitString n, (∃ i : Fin n, u i = true) →
      ∃ v1 v2 v3 : BitString n,
        xorSum n (fun i => u i && v1 i) = false ∧
        xorSum n (fun i => u i && v2 i) = false ∧
        xorSum n (fun i => u i && v3 i) = false ∧
        dirDeriv (dirDeriv (dirDeriv f v3) v2) v1 (zeroBit n) = true) :
    HasCubicCodimGe f 2 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v1, v2, v3, _, _, _, h3⟩ := hw (unitBit ⟨0, hn⟩) ⟨⟨0, hn⟩, by simp [unitBit]⟩
    exact not_isQuad_of_dirDeriv3_true h3
  · intro u b hu hqb
    have hq0 : IsQuad (restrictHyperplane f u false) :=
      restrictHyperplane_shift_isQuad (b0 := b) hf hu hqb false
    obtain ⟨v1, v2, v3, hk1, hk2, hk3, h3⟩ := hw u hu
    apply not_isQuad_of_dirDeriv3_true (v1 := v1) (v2 := v2) (v3 := v3) (x := zeroBit n) _ hq0
    unfold restrictHyperplane
    rw [dirDeriv3_comp_affineMap,
        hyperplaneProjMap_mulVec_fix_ker u v1 hk1,
        hyperplaneProjMap_mulVec_fix_ker u v2 hk2,
        hyperplaneProjMap_mulVec_fix_ker u v3 hk3,
        evalAffine_hyperplaneProjMap_false_zero]
    exact h3

theorem hasCubicCodimGe_3_of_ker_witness {n : Nat} (hn : 1 ≤ n) {f : BitString n → Bool}
    (hf : IsDegLe3 f)
    (hw : ∀ u1 u2 : BitString n, (∃ i : Fin n, u1 i = true) → (∃ i : Fin n, u2 i = true) →
      ∃ v1 v2 v3 : BitString n,
        xorSum n (fun i => u1 i && v1 i) = false ∧
        xorSum n (fun i => u1 i && v2 i) = false ∧
        xorSum n (fun i => u1 i && v3 i) = false ∧
        xorSum n (fun i => u2 i && v1 i) = false ∧
        xorSum n (fun i => u2 i && v2 i) = false ∧
        xorSum n (fun i => u2 i && v3 i) = false ∧
        dirDeriv (dirDeriv (dirDeriv f v3) v2) v1 (zeroBit n) = true) :
    HasCubicCodimGe f 3 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v1, v2, v3, _, _, _, _, _, _, h3⟩ :=
      hw (unitBit ⟨0, hn⟩) (unitBit ⟨0, hn⟩) ⟨⟨0, hn⟩, by simp [unitBit]⟩ ⟨⟨0, hn⟩, by simp [unitBit]⟩
    exact not_isQuad_of_dirDeriv3_true h3
  · intro u1 b1 hu1
    refine ⟨?_, ?_⟩
    · intro hq1
      have hq0 : IsQuad (restrictHyperplane f u1 false) :=
        restrictHyperplane_shift_isQuad (b0 := b1) hf hu1 hq1 false
      obtain ⟨v1, v2, v3, hk1, hk2, hk3, _, _, _, h3⟩ := hw u1 u1 hu1 hu1
      apply not_isQuad_of_dirDeriv3_true (v1 := v1) (v2 := v2) (v3 := v3) (x := zeroBit n) _ hq0
      unfold restrictHyperplane
      rw [dirDeriv3_comp_affineMap,
          hyperplaneProjMap_mulVec_fix_ker u1 v1 hk1,
          hyperplaneProjMap_mulVec_fix_ker u1 v2 hk2,
          hyperplaneProjMap_mulVec_fix_ker u1 v3 hk3,
          evalAffine_hyperplaneProjMap_false_zero]
      exact h3
    · intro u2 b2 hu2 hq12
      have hf1_deg : IsDegLe3 (restrictHyperplane f u1 b1) :=
        isDegLe3_comp_affineMap (hyperplaneProjMap u1 b1) hf
      have hq12_0 : IsQuad (restrictHyperplane (restrictHyperplane f u1 b1) u2 false) :=
        restrictHyperplane_shift_isQuad (b0 := b2) hf1_deg hu2 hq12 false
      have hdiff_q : IsQuad (restrictHyperplane
          (fun x => xor (restrictHyperplane f u1 b1 x) (restrictHyperplane f u1 false x)) u2 false) :=
        isQuad_comp_affineMap (hyperplaneProjMap u2 false) (isQuad_xor_restrictHyperplane_false hf hu1 b1)
      have hq00 : IsQuad (restrictHyperplane (restrictHyperplane f u1 false) u2 false) := by
        obtain ⟨Q, hQ⟩ := isQuad_xor hq12_0 hdiff_q
        refine ⟨Q, fun x => ?_⟩
        rw [← hQ x]
        unfold restrictHyperplane
        dsimp only
        rw [bool_xor_cancel_left]
      obtain ⟨v1, v2, v3, h11, h12, h13, h21, h22, h23, h3⟩ := hw u1 u2 hu1 hu2
      apply not_isQuad_of_dirDeriv3_true (v1 := v1) (v2 := v2) (v3 := v3) (x := zeroBit n) _ hq00
      unfold restrictHyperplane
      rw [dirDeriv3_comp_affineMap (hyperplaneProjMap u2 false) (fun y => f (evalAffine (hyperplaneProjMap u1 false) y)),
          hyperplaneProjMap_mulVec_fix_ker u2 v1 h21,
          hyperplaneProjMap_mulVec_fix_ker u2 v2 h22,
          hyperplaneProjMap_mulVec_fix_ker u2 v3 h23,
          evalAffine_hyperplaneProjMap_false_zero,
          dirDeriv3_comp_affineMap (hyperplaneProjMap u1 false) f,
          hyperplaneProjMap_mulVec_fix_ker u1 v1 h11,
          hyperplaneProjMap_mulVec_fix_ker u1 v2 h12,
          hyperplaneProjMap_mulVec_fix_ker u1 v3 h13,
          evalAffine_hyperplaneProjMap_false_zero]
      exact h3

/-! ### Explicit ANF Degree-3 Evaluators and 3rd Directional Derivative Identity -/

def evalLinear {n : Nat} (ls : List (Fin n)) (x : BitString n) : Bool :=
  ls.foldr (fun i acc => xor (x i) acc) false

def evalPairs {n : Nat} (ps : List (Fin n × Fin n)) (x : BitString n) : Bool :=
  ps.foldr (fun p acc => xor (x p.1 && x p.2) acc) false

def evalTriple {n : Nat} (t : Fin n × Fin n × Fin n) (x : BitString n) : Bool :=
  (x t.1 && x t.2.1) && x t.2.2

def evalTriples {n : Nat} (ts : List (Fin n × Fin n × Fin n)) (x : BitString n) : Bool :=
  ts.foldr (fun t acc => xor (evalTriple t x) acc) false

def tri3OneFast (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Bool) : Bool :=
  xor (a0 && xor (b1 && c2) (c1 && b2))
      (xor (b0 && xor (a1 && c2) (c1 && a2))
           (c0 && xor (a1 && b2) (b1 && a2)))

def evalTri3 {n : Nat} (ts : List (Fin n × Fin n × Fin n)) (v1 v2 v3 : BitString n) : Bool :=
  ts.foldr (fun t acc =>
    xor (tri3OneFast (v1 t.1) (v1 t.2.1) (v1 t.2.2)
                     (v2 t.1) (v2 t.2.1) (v2 t.2.2)
                     (v3 t.1) (v3 t.2.1) (v3 t.2.2)) acc) false

theorem isAffine_coord {n : Nat} (i : Fin n) : IsAffine (fun x : BitString n => x i) :=
  ⟨false, unitBit i, fun x => by
    rw [bool_false_xor]
    have hc : xorSum n (fun j => unitBit i j && x j) = xorSum n (fun j => decide (j = i) && x j) := by
      apply xorSum_congr; intro j; unfold unitBit
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [hc, xorSum_decide_eq]⟩

theorem isQuad_evalLinear {n : Nat} : ∀ (ls : List (Fin n)), IsQuad (evalLinear ls)
  | [] => isQuad_of_isAffine (isAffine_const false)
  | i :: rest => isQuad_xor (isQuad_of_isAffine (isAffine_coord i)) (isQuad_evalLinear rest)

theorem isQuad_evalPairs {n : Nat} : ∀ (ps : List (Fin n × Fin n)), IsQuad (evalPairs ps)
  | [] => isQuad_of_isAffine (isAffine_const false)
  | p :: rest =>
    isQuad_xor (isQuad_affine_mul (isAffine_coord p.1) (isAffine_coord p.2)) (isQuad_evalPairs rest)

theorem dirDeriv_triple_step (a b c a1 b1 c1 : Bool) :
    xor (((xor a a1) && (xor b b1)) && (xor c c1)) ((a && b) && c) =
      xor (xor (a1 && (b && c)) (xor (b1 && (a && c)) (c1 && (a && b))))
          (xor (xor ((a1 && b1) && c) (xor ((a1 && c1) && b) ((b1 && c1) && a)))
               ((a1 && b1) && c1)) := by
  revert a b c a1 b1 c1; decide

theorem dirDeriv2_pair_eq (x y x2 y2 x3 y3 : Bool) :
    xor (((xor (xor x x3) x2) && (xor (xor y y3) y2)) ^^ ((xor x x3) && (xor y y3)))
        (((xor x x2) && (xor y y2)) ^^ (x && y)) =
      xor (x2 && y3) (x3 && y2) := by
  revert x y x2 y2 x3 y3; decide

theorem dirDeriv2_single_const (x x2 x3 : Bool) :
    xor (xor (xor (xor x x3) x2) (xor x x3)) (xor (xor x x2) x) = false := by
  revert x x2 x3; decide

theorem dirDeriv3_evalTriple {n : Nat} (t : Fin n × Fin n × Fin n) (v1 v2 v3 x : BitString n) :
    dirDeriv (dirDeriv (dirDeriv (evalTriple t) v3) v2) v1 x =
      tri3OneFast (v1 t.1) (v1 t.2.1) (v1 t.2.2)
                  (v2 t.1) (v2 t.2.1) (v2 t.2.2)
                  (v3 t.1) (v3 t.2.1) (v3 t.2.2) := by
  have h1 : ∀ z, dirDeriv (evalTriple t) v1 z =
      xor (xor (v1 t.1 && (z t.2.1 && z t.2.2))
               (xor (v1 t.2.1 && (z t.1 && z t.2.2)) (v1 t.2.2 && (z t.1 && z t.2.1))))
          (xor (xor ((v1 t.1 && v1 t.2.1) && z t.2.2)
                    (xor ((v1 t.1 && v1 t.2.2) && z t.2.1) ((v1 t.2.1 && v1 t.2.2) && z t.1)))
               ((v1 t.1 && v1 t.2.1) && v1 t.2.2)) := fun z => by
    unfold dirDeriv evalTriple xorVec
    exact dirDeriv_triple_step (z t.1) (z t.2.1) (z t.2.2) (v1 t.1) (v1 t.2.1) (v1 t.2.2)
  have hcomm1 : dirDeriv (dirDeriv (dirDeriv (evalTriple t) v3) v2) v1 x =
      dirDeriv (dirDeriv (dirDeriv (evalTriple t) v1) v2) v3 x := by
    have hswap12 : ∀ z, dirDeriv (dirDeriv (evalTriple t) v3) v2 z =
        dirDeriv (dirDeriv (evalTriple t) v2) v3 z := fun z => dirDeriv_comm _ v3 v2 z
    rw [dirDeriv_congr hswap12 v1 x]
    rw [dirDeriv_comm (dirDeriv (evalTriple t) v2) v3 v1 x]
    have hswap21 : ∀ z, dirDeriv (dirDeriv (evalTriple t) v2) v1 z =
        dirDeriv (dirDeriv (evalTriple t) v1) v2 z := fun z => dirDeriv_comm _ v2 v1 z
    exact dirDeriv_congr hswap21 v3 x
  rw [hcomm1]
  have hdd_pair : ∀ (i j : Fin n) (k : Bool),
      dirDeriv (dirDeriv (fun z : BitString n => k && (z i && z j)) v2) v3 x =
        (k && xor (v2 i && v3 j) (v3 i && v2 j)) := by
    intro i j k
    unfold dirDeriv xorVec
    dsimp only
    rw [← bool_and_xor_left, ← bool_and_xor_left, ← bool_and_xor_left,
        dirDeriv2_pair_eq (x i) (x j) (v2 i) (v2 j) (v3 i) (v3 j)]
  have hdd_lin : ∀ (i : Fin n) (k : Bool),
      dirDeriv (dirDeriv (fun z : BitString n => k && z i) v2) v3 x = false := by
    intro i k
    unfold dirDeriv xorVec
    dsimp only
    rw [← bool_and_xor_left, ← bool_and_xor_left, ← bool_and_xor_left,
        dirDeriv2_single_const (x i) (v2 i) (v3 i), bool_and_false]
  have hdd_const : ∀ (k : Bool),
      dirDeriv (dirDeriv (fun _ : BitString n => k) v2) v3 x = false := fun k => by
    unfold dirDeriv; simp only [bool_xor_self]
  have h2 : ∀ z, dirDeriv (dirDeriv (evalTriple t) v1) v2 z =
      dirDeriv (fun z =>
        xor (xor (v1 t.1 && (z t.2.1 && z t.2.2))
                 (xor (v1 t.2.1 && (z t.1 && z t.2.2)) (v1 t.2.2 && (z t.1 && z t.2.1))))
            (xor (xor ((v1 t.1 && v1 t.2.1) && z t.2.2)
                      (xor ((v1 t.1 && v1 t.2.2) && z t.2.1) ((v1 t.2.1 && v1 t.2.2) && z t.1)))
                 ((v1 t.1 && v1 t.2.1) && v1 t.2.2))) v2 z :=
    fun z => dirDeriv_congr h1 v2 z
  rw [dirDeriv_congr h2 v3 x]
  have hdd_xor : ∀ (f g : BitString n → Bool),
      dirDeriv (dirDeriv (fun z => xor (f z) (g z)) v2) v3 x =
        xor (dirDeriv (dirDeriv f v2) v3 x) (dirDeriv (dirDeriv g v2) v3 x) := by
    intro f g
    rw [dirDeriv_congr (fun z => dirDeriv_xor f g v2 z) v3 x, dirDeriv_xor]
  rw [hdd_xor, hdd_xor, hdd_xor, hdd_xor, hdd_xor, hdd_xor,
      hdd_pair, hdd_pair, hdd_pair, hdd_lin, hdd_lin, hdd_lin, hdd_const]
  simp only [bool_xor_false, tri3OneFast]
  have hre : ∀ a0 a1 a2 b0 b1 b2 c0 c1 c2 : Bool,
      xor (a0 && xor (b1 && c2) (c1 && b2))
          (xor (a1 && xor (b0 && c2) (c0 && b2)) (a2 && xor (b0 && c1) (c0 && b1))) =
      xor (a0 && xor (b1 && c2) (c1 && b2))
          (xor (b0 && xor (a1 && c2) (c1 && a2)) (c0 && xor (a1 && b2) (b1 && a2))) := by
    decide
  exact hre (v1 t.1) (v1 t.2.1) (v1 t.2.2) (v2 t.1) (v2 t.2.1) (v2 t.2.2) (v3 t.1) (v3 t.2.1) (v3 t.2.2)

theorem isDegLe3_evalTriple {n : Nat} (t : Fin n × Fin n × Fin n) : IsDegLe3 (evalTriple t) := by
  rw [isDegLe3_iff_hasDirDegLe_3]
  intro v3 v2 v1 v0 x
  have hc : ∀ z, dirDeriv (dirDeriv (dirDeriv (evalTriple t) v3) v2) v1 z =
      tri3OneFast (v1 t.1) (v1 t.2.1) (v1 t.2.2)
                  (v2 t.1) (v2 t.2.1) (v2 t.2.2)
                  (v3 t.1) (v3 t.2.1) (v3 t.2.2) :=
    fun z => dirDeriv3_evalTriple t v1 v2 v3 z
  rw [dirDeriv_congr hc v0 x, dirDeriv_const]

theorem isDegLe3_evalTriples {n : Nat} : ∀ (ts : List (Fin n × Fin n × Fin n)), IsDegLe3 (evalTriples ts)
  | [] => isDegLe3_of_isQuad (isQuad_of_isAffine (isAffine_const false))
  | t :: rest => isDegLe3_xor (isDegLe3_evalTriple t) (isDegLe3_evalTriples rest)

theorem dirDeriv3_evalTriples {n : Nat} :
    ∀ (ts : List (Fin n × Fin n × Fin n)) (v1 v2 v3 x : BitString n),
      dirDeriv (dirDeriv (dirDeriv (evalTriples ts) v3) v2) v1 x = evalTri3 ts v1 v2 v3
  | [], _, _, _, _ => by
    unfold evalTriples evalTri3 dirDeriv
    simp only [List.foldr, bool_xor_self]
  | t :: rest, v1, v2, v3, x => by
    change dirDeriv (dirDeriv (dirDeriv (fun z => xor (evalTriple t z) (evalTriples rest z)) v3) v2) v1 x = _
    have h1 : ∀ z, dirDeriv (fun y => xor (evalTriple t y) (evalTriples rest y)) v3 z =
        xor (dirDeriv (evalTriple t) v3 z) (dirDeriv (evalTriples rest) v3 z) :=
      fun z => dirDeriv_xor _ _ v3 z
    have h2 : ∀ z, dirDeriv (dirDeriv (fun y => xor (evalTriple t y) (evalTriples rest y)) v3) v2 z =
        xor (dirDeriv (dirDeriv (evalTriple t) v3) v2 z) (dirDeriv (dirDeriv (evalTriples rest) v3) v2 z) := by
      intro z; rw [dirDeriv_congr h1 v2 z, dirDeriv_xor]
    rw [dirDeriv_congr h2 v1 x, dirDeriv_xor, dirDeriv3_evalTriple, dirDeriv3_evalTriples]
    rfl

theorem dirDeriv3_cubic_plus_quad {n : Nat}
    {f q : BitString n → Bool} (ts : List (Fin n × Fin n × Fin n))
    (hq : IsQuad q) (heq : ∀ x, f x = xor (evalTriples ts x) (q x)) :
    IsDegLe3 f ∧ ∀ v1 v2 v3 x, dirDeriv (dirDeriv (dirDeriv f v3) v2) v1 x = evalTri3 ts v1 v2 v3 := by
  refine ⟨?_, ?_⟩
  · exact isDegLe3_congr (fun x => (heq x).symm)
      (isDegLe3_xor (isDegLe3_evalTriples ts) (isDegLe3_of_isQuad hq))
  · intro v1 v2 v3 x
    have h1 : ∀ z, dirDeriv f v3 z = xor (dirDeriv (evalTriples ts) v3 z) (dirDeriv q v3 z) := by
      intro z; rw [dirDeriv_congr heq v3 z, dirDeriv_xor]
    have h2 : ∀ z, dirDeriv (dirDeriv f v3) v2 z =
        xor (dirDeriv (dirDeriv (evalTriples ts) v3) v2 z) (dirDeriv (dirDeriv q v3) v2 z) := by
      intro z; rw [dirDeriv_congr h1 v2 z, dirDeriv_xor]
    rw [dirDeriv_congr h2 v1 x, dirDeriv_xor, dirDeriv3_evalTriples]
    have hq0 : dirDeriv (dirDeriv (dirDeriv q v3) v2) v1 x = false :=
      ((isQuad_iff_hasDirDegLe_2 q).mp hq) v3 v2 v1 x
    rw [hq0, bool_xor_false]

/-! ### Generic Structural List Triple Finder (Untrusted Oracle + Sound Checker) -/

def findOneInList {α : Type} (P : α → Bool) : List α → Option α
  | [] => none
  | a :: as => if P a then some a else findOneInList P as

def findPairInList {α : Type} (P : α → α → Bool) : List α → Option (α × α)
  | [] => none
  | a :: as =>
    match findOneInList (P a) as with
    | some b => some (a, b)
    | none => findPairInList P as

def findTripleInList {α : Type} (P : α → α → α → Bool) : List α → Option (α × α × α)
  | [] => none
  | a :: as =>
    match findPairInList (P a) as with
    | some (b, c) => some (a, b, c)
    | none => findTripleInList P as

/-! ### 6.2 Fast Pure-Bool `B6` Kernel Engine, `Tr_6(x^13)` and `S6_circulant` (`MC = 4`) -/

abbrev B6 := Bool × Bool × Bool × Bool × Bool × Bool

def b6Get (v : B6) (i : Fin 6) : Bool :=
  match i.val with
  | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2.1 | 3 => v.2.2.2.1 | 4 => v.2.2.2.2.1 | _ => v.2.2.2.2.2

def b6ToBits (v : B6) : BitString 6 := b6Get v

def bitsToB6 (x : BitString 6) : B6 :=
  (x ⟨0, by decide⟩, x ⟨1, by decide⟩, x ⟨2, by decide⟩,
   x ⟨3, by decide⟩, x ⟨4, by decide⟩, x ⟨5, by decide⟩)

theorem b6ToBits_bitsToB6 (x : BitString 6) : b6ToBits (bitsToB6 x) = x := by
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl

def b6Dot (u v : B6) : Bool :=
  xor (u.1 && v.1) (xor (u.2.1 && v.2.1) (xor (u.2.2.1 && v.2.2.1)
    (xor (u.2.2.2.1 && v.2.2.2.1) (xor (u.2.2.2.2.1 && v.2.2.2.2.1) (u.2.2.2.2.2 && v.2.2.2.2.2)))))

theorem b6Dot_eq_xorSum (u v : B6) :
    xorSum 6 (fun i => b6ToBits u i && b6ToBits v i) = b6Dot u v := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5⟩
  rcases v with ⟨v0, v1, v2, v3, v4, v5⟩
  unfold b6Dot b6ToBits b6Get
  simp only [xorSum, bool_false_xor, bool_xor_assoc]

def b6IsZero (u : B6) : Bool :=
  !u.1 && !u.2.1 && !u.2.2.1 && !u.2.2.2.1 && !u.2.2.2.2.1 && !u.2.2.2.2.2

theorem b6IsZero_false_of_exists (u : BitString 6) (hu : ∃ i : Fin 6, u i = true) :
    b6IsZero (bitsToB6 u) = false := by
  obtain ⟨i, hi⟩ := hu
  unfold b6IsZero bitsToB6
  match i with
  | ⟨0, _⟩ => simp only [hi, Bool.not_true, Bool.false_and]
  | ⟨1, _⟩ => simp only [hi, Bool.not_true, Bool.and_false, Bool.false_and]
  | ⟨2, _⟩ => simp only [hi, Bool.not_true, Bool.and_false, Bool.false_and]
  | ⟨3, _⟩ => simp only [hi, Bool.not_true, Bool.and_false, Bool.false_and]
  | ⟨4, _⟩ => simp only [hi, Bool.not_true, Bool.and_false, Bool.false_and]
  | ⟨5, _⟩ => simp only [hi, Bool.not_true, Bool.and_false]

def b6BasisKer (u : B6) : List B6 :=
  let (u0, u1, u2, u3, u4, u5) := u
  if u0 then
    [(u1, true, false, false, false, false),
     (u2, false, true, false, false, false),
     (u3, false, false, true, false, false),
     (u4, false, false, false, true, false),
     (u5, false, false, false, false, true)]
  else if u1 then
    [(true, false, false, false, false, false),
     (false, u2, true, false, false, false),
     (false, u3, false, true, false, false),
     (false, u4, false, false, true, false),
     (false, u5, false, false, false, true)]
  else if u2 then
    [(true, false, false, false, false, false),
     (false, true, false, false, false, false),
     (false, false, u3, true, false, false),
     (false, false, u4, false, true, false),
     (false, false, u5, false, false, true)]
  else if u3 then
    [(true, false, false, false, false, false),
     (false, true, false, false, false, false),
     (false, false, true, false, false, false),
     (false, false, false, u4, true, false),
     (false, false, false, u5, false, true)]
  else if u4 then
    [(true, false, false, false, false, false),
     (false, true, false, false, false, false),
     (false, false, true, false, false, false),
     (false, false, false, true, false, false),
     (false, false, false, false, u5, true)]
  else
    [(true, false, false, false, false, false),
     (false, true, false, false, false, false),
     (false, false, true, false, false, false),
     (false, false, false, true, false, false),
     (false, false, false, false, true, false)]

def checkKerWitness6 (tri : B6 → B6 → B6 → Bool) (u : B6) : Bool :=
  if b6IsZero u then true
  else
    match findTripleInList tri (b6BasisKer u) with
    | none => false
    | some (v1, v2, v3) =>
      !b6Dot u v1 && !b6Dot u v2 && !b6Dot u v3 && tri v1 v2 v3

theorem checkKerWitness6_sound (tri : B6 → B6 → B6 → Bool) (u : B6)
    (hnz : b6IsZero u = false) (h : checkKerWitness6 tri u = true) :
    ∃ v1 v2 v3 : B6,
      b6Dot u v1 = false ∧ b6Dot u v2 = false ∧ b6Dot u v3 = false ∧ tri v1 v2 v3 = true := by
  unfold checkKerWitness6 at h
  rw [hnz] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases hf : findTripleInList tri (b6BasisKer u) with
  | none => rw [hf] at h; cases h
  | some t =>
    rcases t with ⟨v1, v2, v3⟩
    rw [hf] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨v1, v2, v3, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Specification of `Tr_{F_{2^6}/F_2}(x^13) mod (t^6 + t + 1)` on `BitString 6`. -/
def tr6x13Fun (x : BitString 6) : Bool :=
  QuadraticRigidity.CubicWitnesses.trGF64 (QuadraticRigidity.CubicWitnesses.gf64Pow13 (bitsToB6 x))

def tr6Lin : List (Fin 6) := [⟨3, by decide⟩]

def tr6Pairs : List (Fin 6 × Fin 6) :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩),
   (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩),
   (⟨0, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨4, by decide⟩),
   (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩),
   (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨3, by decide⟩, ⟨5, by decide⟩)]

def tr6Triples : List (Fin 6 × Fin 6 × Fin 6) :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩),
   (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩),
   (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩),
   (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩),
   (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩),
   (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩),
   (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩),
   (⟨0, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩),
   (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩),
   (⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩),
   (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩),
   (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩)]

theorem tr6x13Fun_anf_b6 :
    ∀ x0 x1 x2 x3 x4 x5 : Bool,
      let x := b6ToBits (x0, x1, x2, x3, x4, x5)
      tr6x13Fun x = xor (evalTriples tr6Triples x) (xor (evalPairs tr6Pairs x) (evalLinear tr6Lin x)) := by
  decide

theorem tr6x13Fun_anf (x : BitString 6) :
    tr6x13Fun x = xor (evalTriples tr6Triples x) (xor (evalPairs tr6Pairs x) (evalLinear tr6Lin x)) := by
  rw [← b6ToBits_bitsToB6 x]
  rcases bitsToB6 x with ⟨x0, x1, x2, x3, x4, x5⟩
  exact tr6x13Fun_anf_b6 x0 x1 x2 x3 x4 x5

theorem tr6_x13_deg_and_deriv3 :
    IsDegLe3 tr6x13Fun ∧
      ∀ v1 v2 v3 x, dirDeriv (dirDeriv (dirDeriv tr6x13Fun v3) v2) v1 x = evalTri3 tr6Triples v1 v2 v3 :=
  dirDeriv3_cubic_plus_quad tr6Triples
    (isQuad_xor (isQuad_evalPairs tr6Pairs) (isQuad_evalLinear tr6Lin))
    tr6x13Fun_anf

def tr6Tri3B6 (u v w : B6) : Bool :=
  let (u0, u1, u2, u3, u4, u5) := u
  let (v0, v1, v2, v3, v4, v5) := v
  let (w0, w1, w2, w3, w4, w5) := w
  xor (tri3OneFast u0 u1 u2 v0 v1 v2 w0 w1 w2)
  (xor (tri3OneFast u0 u1 u3 v0 v1 v3 w0 w1 w3)
  (xor (tri3OneFast u0 u1 u4 v0 v1 v4 w0 w1 w4)
  (xor (tri3OneFast u0 u2 u3 v0 v2 v3 w0 w2 w3)
  (xor (tri3OneFast u0 u2 u4 v0 v2 v4 w0 w2 w4)
  (xor (tri3OneFast u0 u2 u5 v0 v2 v5 w0 w2 w5)
  (xor (tri3OneFast u0 u3 u5 v0 v3 v5 w0 w3 w5)
  (xor (tri3OneFast u0 u4 u5 v0 v4 v5 w0 w4 w5)
  (xor (tri3OneFast u1 u2 u4 v1 v2 v4 w1 w2 w4)
  (xor (tri3OneFast u1 u2 u5 v1 v2 v5 w1 w2 w5)
  (xor (tri3OneFast u1 u3 u4 v1 v3 v4 w1 w3 w4)
  (xor (tri3OneFast u1 u4 u5 v1 v4 v5 w1 w4 w5)
  (xor (tri3OneFast u2 u3 u4 v2 v3 v4 w2 w3 w4)
  (xor (tri3OneFast u2 u4 u5 v2 v4 v5 w2 w4 w5) false)))))))))))))

theorem tr6Tri3B6_eq_evalTri3 (u v w : B6) :
    tr6Tri3B6 u v w = evalTri3 tr6Triples (b6ToBits u) (b6ToBits v) (b6ToBits w) := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5⟩
  rcases v with ⟨v0, v1, v2, v3, v4, v5⟩
  rcases w with ⟨w0, w1, w2, w3, w4, w5⟩
  simp only [tr6Tri3B6, evalTri3, tr6Triples, List.foldr, b6ToBits, b6Get]

theorem tr6_x13_all_hyperplanes_verified :
    ∀ u0 u1 u2 u3 u4 u5 : Bool, checkKerWitness6 tr6Tri3B6 (u0, u1, u2, u3, u4, u5) = true := by
  decide

theorem tr6_x13_cd3_ge_2 : HasCubicCodimGe tr6x13Fun 2 := by
  refine hasCubicCodimGe_2_of_ker_witness (by decide) tr6_x13_deg_and_deriv3.1 ?_
  intro u hu
  have hnz : b6IsZero (bitsToB6 u) = false := b6IsZero_false_of_exists u hu
  have hchk : checkKerWitness6 tr6Tri3B6 (bitsToB6 u) = true := by
    rcases bitsToB6 u with ⟨u0, u1, u2, u3, u4, u5⟩
    exact tr6_x13_all_hyperplanes_verified u0 u1 u2 u3 u4 u5
  obtain ⟨v1, v2, v3, hk1, hk2, hk3, ht⟩ := checkKerWitness6_sound tr6Tri3B6 (bitsToB6 u) hnz hchk
  refine ⟨b6ToBits v1, b6ToBits v2, b6ToBits v3, ?_, ?_, ?_, ?_⟩
  · rw [← b6ToBits_bitsToB6 u, b6Dot_eq_xorSum]; exact hk1
  · rw [← b6ToBits_bitsToB6 u, b6Dot_eq_xorSum]; exact hk2
  · rw [← b6ToBits_bitsToB6 u, b6Dot_eq_xorSum]; exact hk3
  · rw [tr6_x13_deg_and_deriv3.2, ← tr6Tri3B6_eq_evalTri3]; exact ht

/-- Exact 4-AND `BoolCircuit 6 1 4` witness for `Tr_{F_{2^6}/F_2}(x^13)`. -/
def tr6x13Circuit : BoolCircuit 6 1 4 where
  gates := fun j =>
    match j with
    | ⟨0, _⟩ =>
      ⟨false, b6ToBits (true, true, false, false, false, false), Fin.elim0,
       false, b6ToBits (true, true, true, true, true, false), Fin.elim0⟩
    | ⟨1, _⟩ =>
      ⟨false, b6ToBits (false, false, false, true, false, false), fun _ => false,
       false, b6ToBits (false, false, true, false, true, true), fun _ => false⟩
    | ⟨2, _⟩ =>
      ⟨false, b6ToBits (false, false, false, true, false, true), fun _ => false,
       false, b6ToBits (false, false, true, true, true, true), fun _ => false⟩
    | ⟨3, _⟩ =>
      ⟨false, b6ToBits (false, false, false, false, true, false),
       fun p => match p.val with | 0 => true | 1 => true | _ => false,
       false, b6ToBits (false, true, false, false, true, false),
       fun p => match p.val with | 1 => true | 2 => true | _ => false⟩
  outputs := fun _ =>
    ⟨false, b6ToBits (true, false, false, true, true, false),
     fun g => match g.val with | 0 => true | 3 => true | _ => false⟩

theorem tr6x13Circuit_computes_b6 :
    ∀ x0 x1 x2 x3 x4 x5 : Bool,
      evalCircuit tr6x13Circuit (b6ToBits (x0, x1, x2, x3, x4, x5)) ⟨0, by decide⟩ =
        tr6x13Fun (b6ToBits (x0, x1, x2, x3, x4, x5)) := by
  decide

theorem tr6_x13_mc_le_4 : HasMC (fun _ : Fin 1 => tr6x13Fun) 4 := by
  refine ⟨tr6x13Circuit, fun x r => ?_⟩
  have hr : r = ⟨0, by decide⟩ := Fin.ext (by omega)
  subst hr
  rw [← b6ToBits_bitsToB6 x]
  rcases bitsToB6 x with ⟨x0, x1, x2, x3, x4, x5⟩
  exact tr6x13Circuit_computes_b6 x0 x1 x2 x3 x4 x5

/-- Exact multiplicative complexity of `Tr_{F_{2^6}/F_2}(x^13)`: `MC = 4`. -/
theorem tr6_x13_mc_eq_4 :
    HasMC (fun _ : Fin 1 => tr6x13Fun) 4 ∧ ¬ HasMC (fun _ : Fin 1 => tr6x13Fun) 3 :=
  ⟨tr6_x13_mc_le_4, mc_ge_cd3_add_two (by decide) tr6_x13_deg_and_deriv3.1 tr6_x13_cd3_ge_2⟩

/-- Specification of `S6_circulant` on `BitString 6`. -/
def s6CirculantFun (x : BitString 6) : Bool :=
  QuadraticRigidity.CubicWitnesses.s6CirculantSpec
    (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)
    (x ⟨3, by decide⟩) (x ⟨4, by decide⟩) (x ⟨5, by decide⟩)

def s6Triples : List (Fin 6 × Fin 6 × Fin 6) :=
  [(⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩),
   (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩),
   (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩)]

theorem s6CirculantFun_anf_b6 :
    ∀ x0 x1 x2 x3 x4 x5 : Bool,
      let x := b6ToBits (x0, x1, x2, x3, x4, x5)
      s6CirculantFun x = xor (evalTriples s6Triples x) false := by
  decide

theorem s6CirculantFun_anf (x : BitString 6) :
    s6CirculantFun x = xor (evalTriples s6Triples x) false := by
  rw [← b6ToBits_bitsToB6 x]
  rcases bitsToB6 x with ⟨x0, x1, x2, x3, x4, x5⟩
  exact s6CirculantFun_anf_b6 x0 x1 x2 x3 x4 x5

theorem s6_circulant_deg_and_deriv3 :
    IsDegLe3 s6CirculantFun ∧
      ∀ v1 v2 v3 x, dirDeriv (dirDeriv (dirDeriv s6CirculantFun v3) v2) v1 x = evalTri3 s6Triples v1 v2 v3 :=
  dirDeriv3_cubic_plus_quad s6Triples (isQuad_of_isAffine (isAffine_const false)) s6CirculantFun_anf

def s6Tri3B6 (u v w : B6) : Bool :=
  let (u0, u1, u2, u3, u4, u5) := u
  let (v0, v1, v2, v3, v4, v5) := v
  let (w0, w1, w2, w3, w4, w5) := w
  xor (tri3OneFast u0 u2 u4 v0 v2 v4 w0 w2 w4)
  (xor (tri3OneFast u0 u3 u5 v0 v3 v5 w0 w3 w5)
  (xor (tri3OneFast u1 u2 u5 v1 v2 v5 w1 w2 w5)
  (xor (tri3OneFast u1 u3 u4 v1 v3 v4 w1 w3 w4) false)))

theorem s6Tri3B6_eq_evalTri3 (u v w : B6) :
    s6Tri3B6 u v w = evalTri3 s6Triples (b6ToBits u) (b6ToBits v) (b6ToBits w) := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5⟩
  rcases v with ⟨v0, v1, v2, v3, v4, v5⟩
  rcases w with ⟨w0, w1, w2, w3, w4, w5⟩
  rfl

theorem s6_circulant_all_hyperplanes_verified :
    ∀ u0 u1 u2 u3 u4 u5 : Bool, checkKerWitness6 s6Tri3B6 (u0, u1, u2, u3, u4, u5) = true := by
  decide

theorem s6_circulant_cd3_ge_2 : HasCubicCodimGe s6CirculantFun 2 := by
  refine hasCubicCodimGe_2_of_ker_witness (by decide) s6_circulant_deg_and_deriv3.1 ?_
  intro u hu
  have hnz : b6IsZero (bitsToB6 u) = false := b6IsZero_false_of_exists u hu
  have hchk : checkKerWitness6 s6Tri3B6 (bitsToB6 u) = true := by
    rcases bitsToB6 u with ⟨u0, u1, u2, u3, u4, u5⟩
    exact s6_circulant_all_hyperplanes_verified u0 u1 u2 u3 u4 u5
  obtain ⟨v1, v2, v3, hk1, hk2, hk3, ht⟩ := checkKerWitness6_sound s6Tri3B6 (bitsToB6 u) hnz hchk
  refine ⟨b6ToBits v1, b6ToBits v2, b6ToBits v3, ?_, ?_, ?_, ?_⟩
  · rw [← b6ToBits_bitsToB6 u, b6Dot_eq_xorSum]; exact hk1
  · rw [← b6ToBits_bitsToB6 u, b6Dot_eq_xorSum]; exact hk2
  · rw [← b6ToBits_bitsToB6 u, b6Dot_eq_xorSum]; exact hk3
  · rw [s6_circulant_deg_and_deriv3.2, ← s6Tri3B6_eq_evalTri3]; exact ht

/-- Exact 4-AND depth-2 `BoolCircuit 6 1 4` witness for `S6_circulant`. -/
def s6CirculantCircuit : BoolCircuit 6 1 4 where
  gates := fun j =>
    match j with
    | ⟨0, _⟩ =>
      ⟨false, b6ToBits (false, false, true, true, true, true), Fin.elim0,
       false, b6ToBits (true, true, true, true, false, false), Fin.elim0⟩
    | ⟨1, _⟩ =>
      ⟨false, b6ToBits (false, false, false, true, true, false), fun _ => false,
       false, b6ToBits (true, false, true, true, true, false), fun _ => false⟩
    | ⟨2, _⟩ =>
      ⟨false, b6ToBits (false, false, true, false, false, true), fun _ => false,
       false, b6ToBits (false, true, false, true, false, false), fun _ => false⟩
    | ⟨3, _⟩ =>
      ⟨false, b6ToBits (false, true, false, false, false, false),
       fun p => match p.val with | 1 => true | 2 => true | _ => false,
       false, b6ToBits (false, true, true, true, false, false),
       fun _ => true⟩
  outputs := fun _ =>
    ⟨false, b6ToBits (false, true, false, false, false, false),
     fun g => match g.val with | 0 => false | _ => true⟩

theorem s6CirculantCircuit_computes_b6 :
    ∀ x0 x1 x2 x3 x4 x5 : Bool,
      evalCircuit s6CirculantCircuit (b6ToBits (x0, x1, x2, x3, x4, x5)) ⟨0, by decide⟩ =
        s6CirculantFun (b6ToBits (x0, x1, x2, x3, x4, x5)) := by
  decide

theorem s6_circulant_mc_le_4 : HasMC (fun _ : Fin 1 => s6CirculantFun) 4 := by
  refine ⟨s6CirculantCircuit, fun x r => ?_⟩
  have hr : r = ⟨0, by decide⟩ := Fin.ext (by omega)
  subst hr
  rw [← b6ToBits_bitsToB6 x]
  rcases bitsToB6 x with ⟨x0, x1, x2, x3, x4, x5⟩
  exact s6CirculantCircuit_computes_b6 x0 x1 x2 x3 x4 x5

/-- Exact multiplicative complexity of `S6_circulant`: `MC = 4`. -/
theorem s6_circulant_mc_eq_4 :
    HasMC (fun _ : Fin 1 => s6CirculantFun) 4 ∧ ¬ HasMC (fun _ : Fin 1 => s6CirculantFun) 3 :=
  ⟨s6_circulant_mc_le_4, mc_ge_cd3_add_two (by decide) s6_circulant_deg_and_deriv3.1 s6_circulant_cd3_ge_2⟩

/-! ### 6.3 Exact `GF(2^7)` Field, Frobenius Symmetry, and `Tr_7(x^7)` (`MC ≥ 5`) -/

abbrev B7 := Bool × Bool × Bool × Bool × Bool × Bool × Bool

def b7Zero : B7 := (false, false, false, false, false, false, false)

def b7Get (v : B7) (i : Fin 7) : Bool :=
  match i.val with
  | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2.1 | 3 => v.2.2.2.1
  | 4 => v.2.2.2.2.1 | 5 => v.2.2.2.2.2.1 | _ => v.2.2.2.2.2.2

def b7ToBits (v : B7) : BitString 7 := b7Get v

def bitsToB7 (x : BitString 7) : B7 :=
  (x ⟨0, by decide⟩, x ⟨1, by decide⟩, x ⟨2, by decide⟩, x ⟨3, by decide⟩,
   x ⟨4, by decide⟩, x ⟨5, by decide⟩, x ⟨6, by decide⟩)

theorem b7ToBits_bitsToB7 (x : BitString 7) : b7ToBits (bitsToB7 x) = x := by
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl

def b7Xor (a b : B7) : B7 :=
  (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2.1 b.2.2.1, xor a.2.2.2.1 b.2.2.2.1,
   xor a.2.2.2.2.1 b.2.2.2.2.1, xor a.2.2.2.2.2.1 b.2.2.2.2.2.1, xor a.2.2.2.2.2.2 b.2.2.2.2.2.2)

theorem b7ToBits_b7Xor (a b : B7) : b7ToBits (b7Xor a b) = xorVec (b7ToBits a) (b7ToBits b) := by
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl

def b7Dot (u v : B7) : Bool :=
  xor (u.1 && v.1) (xor (u.2.1 && v.2.1) (xor (u.2.2.1 && v.2.2.1)
    (xor (u.2.2.2.1 && v.2.2.2.1) (xor (u.2.2.2.2.1 && v.2.2.2.2.1)
      (xor (u.2.2.2.2.2.1 && v.2.2.2.2.2.1) (u.2.2.2.2.2.2 && v.2.2.2.2.2.2))))))

theorem b7Dot_eq_xorSum (u v : B7) :
    xorSum 7 (fun i => b7ToBits u i && b7ToBits v i) = b7Dot u v := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6⟩
  rcases v with ⟨v0, v1, v2, v3, v4, v5, v6⟩
  unfold b7Dot b7ToBits b7Get
  simp only [xorSum, bool_false_xor, bool_xor_assoc]

theorem b7Dot_xor_left (u1 u2 v : B7) : b7Dot (b7Xor u1 u2) v = xor (b7Dot u1 v) (b7Dot u2 v) := by
  rw [← b7Dot_eq_xorSum, ← b7Dot_eq_xorSum, ← b7Dot_eq_xorSum, ← xorSum_xor]
  apply xorSum_congr; intro i
  rw [b7ToBits_b7Xor]; unfold xorVec; exact bool_and_xor_right _ _ _

def b7IsZero (u : B7) : Bool :=
  !u.1 && !u.2.1 && !u.2.2.1 && !u.2.2.2.1 && !u.2.2.2.2.1 && !u.2.2.2.2.2.1 && !u.2.2.2.2.2.2

theorem b7IsZero_false_of_exists (u : BitString 7) (hu : ∃ i : Fin 7, u i = true) :
    b7IsZero (bitsToB7 u) = false := by
  obtain ⟨i, hi⟩ := hu
  unfold b7IsZero bitsToB7
  match i with
  | ⟨0, _⟩ => simp only [hi, Bool.not_true, Bool.false_and]
  | ⟨1, _⟩ => simp only [hi, Bool.not_true, Bool.and_false, Bool.false_and]
  | ⟨2, _⟩ => simp only [hi, Bool.not_true, Bool.and_false, Bool.false_and]
  | ⟨3, _⟩ => simp only [hi, Bool.not_true, Bool.and_false, Bool.false_and]
  | ⟨4, _⟩ => simp only [hi, Bool.not_true, Bool.and_false, Bool.false_and]
  | ⟨5, _⟩ => simp only [hi, Bool.not_true, Bool.and_false, Bool.false_and]
  | ⟨6, _⟩ => simp only [hi, Bool.not_true, Bool.and_false]

/-- Arithmetic in `F_{2^7} = F_2[t] / (t^7 + t + 1)`. -/
def gf128MulT (a : B7) : B7 :=
  (a.2.2.2.2.2.2, xor a.1 a.2.2.2.2.2.2, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1)

def gf128Mul (a b : B7) : B7 :=
  let a1 := gf128MulT a
  let a2 := gf128MulT a1
  let a3 := gf128MulT a2
  let a4 := gf128MulT a3
  let a5 := gf128MulT a4
  let a6 := gf128MulT a5
  let s0 := if b.1 then a else b7Zero
  let s1 := if b.2.1 then b7Xor s0 a1 else s0
  let s2 := if b.2.2.1 then b7Xor s1 a2 else s1
  let s3 := if b.2.2.2.1 then b7Xor s2 a3 else s2
  let s4 := if b.2.2.2.2.1 then b7Xor s3 a4 else s3
  let s5 := if b.2.2.2.2.2.1 then b7Xor s4 a5 else s4
  if b.2.2.2.2.2.2 then b7Xor s5 a6 else s5

def gf128Sq (a : B7) : B7 := gf128Mul a a

def gf128Pow7 (a : B7) : B7 :=
  let a2 := gf128Sq a
  let a4 := gf128Sq a2
  gf128Mul a (gf128Mul a2 a4)

def trGF128 (a : B7) : Bool :=
  let a2 := gf128Sq a
  let a4 := gf128Sq a2
  let a8 := gf128Sq a4
  let a16 := gf128Sq a8
  let a32 := gf128Sq a16
  let a64 := gf128Sq a32
  (b7Xor (b7Xor (b7Xor a a2) (b7Xor a4 a8)) (b7Xor (b7Xor a16 a32) a64)).1

/-- Specification of `Tr_{F_{2^7}/F_2}(x^7) mod (t^7 + t + 1)` on `BitString 7`. -/
def tr7x7Fun (x : BitString 7) : Bool :=
  trGF128 (gf128Pow7 (bitsToB7 x))

def tr7Lin : List (Fin 7) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]

def tr7Pairs : List (Fin 7 × Fin 7) :=
  [(⟨0, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩),
   (⟨1, by decide⟩, ⟨4, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩),
   (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨4, by decide⟩),
   (⟨2, by decide⟩, ⟨5, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩),
   (⟨3, by decide⟩, ⟨5, by decide⟩), (⟨3, by decide⟩, ⟨6, by decide⟩),
   (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩),
   (⟨5, by decide⟩, ⟨6, by decide⟩)]

def tr7Triples : List (Fin 7 × Fin 7 × Fin 7) :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩),
   (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩),
   (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩),
   (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩),
   (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩),
   (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩),
   (⟨0, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩),
   (⟨0, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩),
   (⟨0, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩),
   (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩),
   (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩),
   (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩),
   (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩),
   (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩),
   (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩),
   (⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩),
   (⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩)]

theorem tr7x7Fun_anf_b7 :
    ∀ x0 x1 x2 x3 x4 x5 x6 : Bool,
      let x := b7ToBits (x0, x1, x2, x3, x4, x5, x6)
      tr7x7Fun x = xor (evalTriples tr7Triples x) (xor (evalPairs tr7Pairs x) (evalLinear tr7Lin x)) := by
  decide

theorem tr7x7Fun_anf (x : BitString 7) :
    tr7x7Fun x = xor (evalTriples tr7Triples x) (xor (evalPairs tr7Pairs x) (evalLinear tr7Lin x)) := by
  rw [← b7ToBits_bitsToB7 x]
  rcases bitsToB7 x with ⟨x0, x1, x2, x3, x4, x5, x6⟩
  exact tr7x7Fun_anf_b7 x0 x1 x2 x3 x4 x5 x6

theorem tr7_x7_deg_and_deriv3 :
    IsDegLe3 tr7x7Fun ∧
      ∀ v1 v2 v3 x, dirDeriv (dirDeriv (dirDeriv tr7x7Fun v3) v2) v1 x = evalTri3 tr7Triples v1 v2 v3 :=
  dirDeriv3_cubic_plus_quad tr7Triples
    (isQuad_xor (isQuad_evalPairs tr7Pairs) (isQuad_evalLinear tr7Lin))
    tr7x7Fun_anf

def tr7Tri3B7 (u v w : B7) : Bool :=
  let (u0, u1, u2, u3, u4, u5, u6) := u
  let (v0, v1, v2, v3, v4, v5, v6) := v
  let (w0, w1, w2, w3, w4, w5, w6) := w
  xor (tri3OneFast u0 u1 u5 v0 v1 v5 w0 w1 w5)
  (xor (tri3OneFast u0 u1 u6 v0 v1 v6 w0 w1 w6)
  (xor (tri3OneFast u0 u2 u3 v0 v2 v3 w0 w2 w3)
  (xor (tri3OneFast u0 u2 u5 v0 v2 v5 w0 w2 w5)
  (xor (tri3OneFast u0 u3 u4 v0 v3 v4 w0 w3 w4)
  (xor (tri3OneFast u0 u3 u6 v0 v3 v6 w0 w3 w6)
  (xor (tri3OneFast u0 u4 u5 v0 v4 v5 w0 w4 w5)
  (xor (tri3OneFast u0 u4 u6 v0 v4 v6 w0 w4 w6)
  (xor (tri3OneFast u0 u5 u6 v0 v5 v6 w0 w5 w6)
  (xor (tri3OneFast u1 u2 u3 v1 v2 v3 w1 w2 w3)
  (xor (tri3OneFast u1 u2 u4 v1 v2 v4 w1 w2 w4)
  (xor (tri3OneFast u1 u2 u5 v1 v2 v5 w1 w2 w5)
  (xor (tri3OneFast u1 u2 u6 v1 v2 v6 w1 w2 w6)
  (xor (tri3OneFast u1 u3 u4 v1 v3 v4 w1 w3 w4)
  (xor (tri3OneFast u1 u3 u5 v1 v3 v5 w1 w3 w5)
  (xor (tri3OneFast u1 u3 u6 v1 v3 v6 w1 w3 w6)
  (xor (tri3OneFast u2 u3 u4 v2 v3 v4 w2 w3 w4)
  (xor (tri3OneFast u2 u3 u5 v2 v3 v5 w2 w3 w5)
  (xor (tri3OneFast u2 u4 u6 v2 v4 v6 w2 w4 w6)
  (xor (tri3OneFast u2 u5 u6 v2 v5 v6 w2 w5 w6)
  (xor (tri3OneFast u3 u4 u6 v3 v4 v6 w3 w4 w6) false))))))))))))))))))))

theorem tr7Tri3B7_eq_evalTri3 (u v w : B7) :
    tr7Tri3B7 u v w = evalTri3 tr7Triples (b7ToBits u) (b7ToBits v) (b7ToBits w) := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6⟩
  rcases v with ⟨v0, v1, v2, v3, v4, v5, v6⟩
  rcases w with ⟨w0, w1, w2, w3, w4, w5, w6⟩
  simp only [tr7Tri3B7, evalTri3, tr7Triples, List.foldr, b7ToBits, b7Get]

/-- Frobenius automorphism `x ↦ x^2` in `F_{2^7}` (`mod t^7 + t + 1`) and its dual transpose. -/
def frob7 (x : B7) : B7 :=
  let (x0, x1, x2, x3, x4, x5, x6) := x
  (x0, x4, xor x1 x4, x5, xor x2 x5, x6, xor x3 x6)

def frob7T (u : B7) : B7 :=
  let (u0, u1, u2, u3, u4, u5, u6) := u
  (u0, u2, u4, u6, xor u1 u2, xor u3 u4, xor u5 u6)

def frob7Pow : Nat → B7 → B7
  | 0, x => x
  | k + 1, x => frob7 (frob7Pow k x)

def frob7TPow : Nat → B7 → B7
  | 0, u => u
  | k + 1, u => frob7T (frob7TPow k u)

theorem frob7_xor (x y : B7) : frob7 (b7Xor x y) = b7Xor (frob7 x) (frob7 y) := by
  rcases x with ⟨x0, x1, x2, x3, x4, x5, x6⟩
  rcases y with ⟨y0, y1, y2, y3, y4, y5, y6⟩
  unfold frob7 b7Xor; dsimp only
  have h4 : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide
  rw [h4 x1 y1 x4 y4, h4 x2 y2 x5 y5, h4 x3 y3 x6 y6]

theorem frob7Pow_xor : ∀ (k : Nat) (x y : B7),
    frob7Pow k (b7Xor x y) = b7Xor (frob7Pow k x) (frob7Pow k y)
  | 0, _, _ => rfl
  | k + 1, x, y => by simp only [frob7Pow, frob7Pow_xor k x y, frob7_xor]

theorem b7Dot_frob7 (u x : B7) : b7Dot u (frob7 x) = b7Dot (frob7T u) x := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6⟩
  rcases x with ⟨x0, x1, x2, x3, x4, x5, x6⟩
  unfold b7Dot frob7 frob7T; dsimp only
  rw [bool_and_xor_left u2 x1 x4, bool_and_xor_left u4 x2 x5, bool_and_xor_left u6 x3 x6,
      bool_and_xor_right u1 u2 x4, bool_and_xor_right u3 u4 x5, bool_and_xor_right u5 u6 x6]
  generalize (u0 && x0) = a0; generalize (u1 && x4) = a1; generalize (u2 && x1) = a2
  generalize (u2 && x4) = a3; generalize (u3 && x5) = a4; generalize (u4 && x2) = a5
  generalize (u4 && x5) = a6; generalize (u5 && x6) = a7; generalize (u6 && x3) = a8
  generalize (u6 && x6) = a9
  have hpair : ∀ p q r s : Bool, xor p (xor (xor q r) s) = xor q (xor (xor p r) s) := by decide
  have hrot : ∀ p q r : Bool, xor p (xor q r) = xor q (xor p r) := by decide
  rw [hpair a1 a2 a3, hpair a4 a5 a6, hrot a7 a8 a9,
      hrot (xor a4 a6) a8, hrot (xor a1 a3) a5, hrot (xor a1 a3) a8]

theorem b7Dot_frob7Pow : ∀ (k : Nat) (u x : B7),
    b7Dot u (frob7Pow k x) = b7Dot (frob7TPow k u) x
  | 0, _, _ => rfl
  | k + 1, u, x => by
    unfold frob7Pow frob7TPow
    rw [b7Dot_frob7, b7Dot_frob7Pow k (frob7T u) x]
    have hcomm : ∀ (m : Nat) (w : B7), frob7TPow m (frob7T w) = frob7T (frob7TPow m w) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih => intro w; simp only [frob7TPow, ih]
    rw [hcomm]

theorem tr7x7_frob7_inv_b7 :
    ∀ x0 x1 x2 x3 x4 x5 x6 : Bool,
      tr7x7Fun (b7ToBits (frob7 (x0, x1, x2, x3, x4, x5, x6))) =
        tr7x7Fun (b7ToBits (x0, x1, x2, x3, x4, x5, x6)) := by
  decide

theorem tr7x7_frob7_inv (x : B7) : tr7x7Fun (b7ToBits (frob7 x)) = tr7x7Fun (b7ToBits x) := by
  rcases x with ⟨x0, x1, x2, x3, x4, x5, x6⟩
  exact tr7x7_frob7_inv_b7 x0 x1 x2 x3 x4 x5 x6

theorem tr7x7_frob7Pow_inv : ∀ (k : Nat) (x : B7),
    tr7x7Fun (b7ToBits (frob7Pow k x)) = tr7x7Fun (b7ToBits x)
  | 0, _ => rfl
  | k + 1, x => by
    simp only [frob7Pow]
    rw [tr7x7_frob7_inv, tr7x7_frob7Pow_inv k x]

theorem dirDeriv3_tr7_frob7Pow (k : Nat) (v1 v2 v3 x : B7) :
    dirDeriv (dirDeriv (dirDeriv tr7x7Fun (b7ToBits (frob7Pow k v3)))
      (b7ToBits (frob7Pow k v2))) (b7ToBits (frob7Pow k v1)) (b7ToBits (frob7Pow k x)) =
    dirDeriv (dirDeriv (dirDeriv tr7x7Fun (b7ToBits v3))
      (b7ToBits v2)) (b7ToBits v1) (b7ToBits x) := by
  have h1 : ∀ v y, dirDeriv tr7x7Fun (b7ToBits (frob7Pow k v)) (b7ToBits (frob7Pow k y)) =
      dirDeriv tr7x7Fun (b7ToBits v) (b7ToBits y) := by
    intro v y
    change xor (tr7x7Fun (xorVec (b7ToBits (frob7Pow k y)) (b7ToBits (frob7Pow k v))))
               (tr7x7Fun (b7ToBits (frob7Pow k y))) =
           xor (tr7x7Fun (xorVec (b7ToBits y) (b7ToBits v))) (tr7x7Fun (b7ToBits y))
    rw [← b7ToBits_b7Xor, ← frob7Pow_xor, tr7x7_frob7Pow_inv, tr7x7_frob7Pow_inv, b7ToBits_b7Xor]
  have h2 : ∀ v a y, dirDeriv (dirDeriv tr7x7Fun (b7ToBits (frob7Pow k a)))
      (b7ToBits (frob7Pow k v)) (b7ToBits (frob7Pow k y)) =
      dirDeriv (dirDeriv tr7x7Fun (b7ToBits a)) (b7ToBits v) (b7ToBits y) := by
    intro v a y
    change xor (dirDeriv tr7x7Fun (b7ToBits (frob7Pow k a))
                 (xorVec (b7ToBits (frob7Pow k y)) (b7ToBits (frob7Pow k v))))
               (dirDeriv tr7x7Fun (b7ToBits (frob7Pow k a)) (b7ToBits (frob7Pow k y))) =
           xor (dirDeriv tr7x7Fun (b7ToBits a) (xorVec (b7ToBits y) (b7ToBits v)))
               (dirDeriv tr7x7Fun (b7ToBits a) (b7ToBits y))
    rw [← b7ToBits_b7Xor, ← frob7Pow_xor, h1 a (b7Xor y v), h1 a y, b7ToBits_b7Xor]
  change xor (dirDeriv (dirDeriv tr7x7Fun (b7ToBits (frob7Pow k v3))) (b7ToBits (frob7Pow k v2))
               (xorVec (b7ToBits (frob7Pow k x)) (b7ToBits (frob7Pow k v1))))
             (dirDeriv (dirDeriv tr7x7Fun (b7ToBits (frob7Pow k v3))) (b7ToBits (frob7Pow k v2))
               (b7ToBits (frob7Pow k x))) =
         xor (dirDeriv (dirDeriv tr7x7Fun (b7ToBits v3)) (b7ToBits v2) (xorVec (b7ToBits x) (b7ToBits v1)))
             (dirDeriv (dirDeriv tr7x7Fun (b7ToBits v3)) (b7ToBits v2) (b7ToBits x))
  rw [← b7ToBits_b7Xor, ← frob7Pow_xor, h2 v2 v3 (b7Xor x v1), h2 v2 v3 x, b7ToBits_b7Xor]

theorem frob7Pow_zero : ∀ k : Nat, frob7Pow k b7Zero = b7Zero
  | 0 => rfl
  | k + 1 => by
    change frob7 (frob7Pow k b7Zero) = b7Zero
    rw [frob7Pow_zero k]
    rfl

def reps19_g1 : List B7 :=
  [(true, false, false, false, false, false, false),
   (false, true, false, false, false, false, false),
   (true, true, false, false, false, false, false),
   (false, false, true, false, false, false, false)]

def reps19_g2 : List B7 :=
  [(true, false, true, false, false, false, false),
   (false, false, false, true, false, false, false),
   (true, false, false, true, false, false, false),
   (false, true, false, true, false, false, false)]

def reps19_g3 : List B7 :=
  [(true, true, false, true, false, false, false),
   (false, false, true, true, false, false, false),
   (true, false, true, true, false, false, false),
   (false, true, true, true, false, false, false)]

def reps19_g4 : List B7 :=
  [(true, true, true, true, false, false, false),
   (false, true, true, false, true, false, false),
   (true, true, true, false, true, false, false),
   (false, true, false, true, false, true, false)]

def reps19_g5 : List B7 :=
  [(true, true, false, true, false, true, false),
   (false, false, false, true, true, true, false),
   (true, false, false, true, true, true, false)]

/-- 19 `frob7T`-orbit representatives covering all 127 nonzero hyperplanes of `F_2^7`. -/
def reps19 : List B7 :=
  reps19_g1 ++ reps19_g2 ++ reps19_g3 ++ reps19_g4 ++ reps19_g5

def b7Eq (a b : B7) : Bool :=
  (a.1 == b.1) && (a.2.1 == b.2.1) && (a.2.2.1 == b.2.2.1) && (a.2.2.2.1 == b.2.2.2.1) &&
  (a.2.2.2.2.1 == b.2.2.2.2.1) && (a.2.2.2.2.2.1 == b.2.2.2.2.2.1) && (a.2.2.2.2.2.2 == b.2.2.2.2.2.2)

theorem b7Eq_eq_true (a b : B7) (h : b7Eq a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6⟩
  unfold b7Eq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

def inReps19 (u : B7) : Bool := reps19.any (b7Eq u)

def findFrobOrbitIdx (u : B7) : Option Nat :=
  if inReps19 u then some 0
  else if inReps19 (frob7TPow 1 u) then some 1
  else if inReps19 (frob7TPow 2 u) then some 2
  else if inReps19 (frob7TPow 3 u) then some 3
  else if inReps19 (frob7TPow 4 u) then some 4
  else if inReps19 (frob7TPow 5 u) then some 5
  else if inReps19 (frob7TPow 6 u) then some 6
  else none

theorem frob7T_hits_reps19_b7 :
    ∀ u0 u1 u2 u3 u4 u5 u6 : Bool,
      let u : B7 := (u0, u1, u2, u3, u4, u5, u6)
      b7IsZero u || (findFrobOrbitIdx u).isSome = true := by
  decide

theorem frob7T_hits_reps19 (u : B7) (hnz : b7IsZero u = false) :
    ∃ k : Nat, frob7TPow k u ∈ reps19 := by
  have h0 : b7IsZero u || (findFrobOrbitIdx u).isSome = true := by
    rcases u with ⟨u0, u1, u2, u3, u4, u5, u6⟩
    exact frob7T_hits_reps19_b7 u0 u1 u2 u3 u4 u5 u6
  rw [hnz, Bool.false_or] at h0
  have hmem : ∀ w : B7, inReps19 w = true → w ∈ reps19 := by
    intro w hw
    unfold inReps19 at hw
    rw [List.any_eq_true] at hw
    obtain ⟨r, hr, heq⟩ := hw
    rw [b7Eq_eq_true w r heq]
    exact hr
  unfold findFrobOrbitIdx at h0
  split at h0
  · rename_i h; exact ⟨0, hmem _ h⟩
  · split at h0
    · rename_i h; exact ⟨1, hmem _ h⟩
    · split at h0
      · rename_i h; exact ⟨2, hmem _ h⟩
      · split at h0
        · rename_i h; exact ⟨3, hmem _ h⟩
        · split at h0
          · rename_i h; exact ⟨4, hmem _ h⟩
          · split at h0
            · rename_i h; exact ⟨5, hmem _ h⟩
            · split at h0
              · rename_i h; exact ⟨6, hmem _ h⟩
              · cases h0

def minBit7 (u : B7) : Fin 7 :=
  if u.1 then ⟨0, by decide⟩
  else if u.2.1 then ⟨1, by decide⟩
  else if u.2.2.1 then ⟨2, by decide⟩
  else if u.2.2.2.1 then ⟨3, by decide⟩
  else if u.2.2.2.2.1 then ⟨4, by decide⟩
  else if u.2.2.2.2.2.1 then ⟨5, by decide⟩
  else ⟨6, by decide⟩

theorem b7Get_minBit7 (u : B7) (hnz : b7IsZero u = false) : b7Get u (minBit7 u) = true := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6⟩
  unfold b7IsZero at hnz
  unfold minBit7 b7Get
  cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> cases u5 <;> cases u6 <;>
    simp at hnz ⊢

def insertFalseAt7 (p : Fin 7) (a0 a1 a2 a3 a4 a5 : Bool) : B7 :=
  match p.val with
  | 0 => (false, a0, a1, a2, a3, a4, a5)
  | 1 => (a0, false, a1, a2, a3, a4, a5)
  | 2 => (a0, a1, false, a2, a3, a4, a5)
  | 3 => (a0, a1, a2, false, a3, a4, a5)
  | 4 => (a0, a1, a2, a3, false, a4, a5)
  | 5 => (a0, a1, a2, a3, a4, false, a5)
  | _ => (a0, a1, a2, a3, a4, a5, false)

theorem exists_insertFalseAt7 (p : Fin 7) (w : B7) (hw : b7Get w p = false) :
    ∃ a0 a1 a2 a3 a4 a5 : Bool, w = insertFalseAt7 p a0 a1 a2 a3 a4 a5 := by
  rcases w with ⟨w0, w1, w2, w3, w4, w5, w6⟩
  match p with
  | ⟨0, _⟩ => dsimp only [b7Get] at hw; subst hw; exact ⟨w1, w2, w3, w4, w5, w6, rfl⟩
  | ⟨1, _⟩ => dsimp only [b7Get] at hw; subst hw; exact ⟨w0, w2, w3, w4, w5, w6, rfl⟩
  | ⟨2, _⟩ => dsimp only [b7Get] at hw; subst hw; exact ⟨w0, w1, w3, w4, w5, w6, rfl⟩
  | ⟨3, _⟩ => dsimp only [b7Get] at hw; subst hw; exact ⟨w0, w1, w2, w4, w5, w6, rfl⟩
  | ⟨4, _⟩ => dsimp only [b7Get] at hw; subst hw; exact ⟨w0, w1, w2, w3, w5, w6, rfl⟩
  | ⟨5, _⟩ => dsimp only [b7Get] at hw; subst hw; exact ⟨w0, w1, w2, w3, w4, w6, rfl⟩
  | ⟨6, _⟩ => dsimp only [b7Get] at hw; subst hw; exact ⟨w0, w1, w2, w3, w4, w5, rfl⟩

def b7FlipBit (v : B7) (p : Nat) : B7 :=
  match p with
  | 0 => (!v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2)
  | 1 => (v.1, !v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2)
  | 2 => (v.1, v.2.1, !v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2)
  | 3 => (v.1, v.2.1, v.2.2.1, !v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2)
  | 4 => (v.1, v.2.1, v.2.2.1, v.2.2.2.1, !v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2)
  | 5 => (v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, !v.2.2.2.2.2.1, v.2.2.2.2.2.2)
  | _ => (v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, !v.2.2.2.2.2.2)

def b7GetNat (v : B7) (j : Nat) : Bool :=
  match j with
  | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2.1 | 3 => v.2.2.2.1
  | 4 => v.2.2.2.2.1 | 5 => v.2.2.2.2.2.1 | _ => v.2.2.2.2.2.2

def b7UnitNat (j : Nat) : B7 :=
  match j with
  | 0 => (true, false, false, false, false, false, false)
  | 1 => (false, true, false, false, false, false, false)
  | 2 => (false, false, true, false, false, false, false)
  | 3 => (false, false, false, true, false, false, false)
  | 4 => (false, false, false, false, true, false, false)
  | 5 => (false, false, false, false, false, true, false)
  | _ => (false, false, false, false, false, false, true)

/-- Construct basis of `ker(u1) ∩ ker(u2)` assuming `u1 ≠ 0` and `u2 (minBit7 u1) = false`. -/
def b7BasisKer2 (u1 u2 : B7) : List B7 :=
  let p1 := (minBit7 u1).val
  if b7IsZero u2 then
    let add1 (j : Nat) (acc : List B7) : List B7 :=
      if j == p1 then acc
      else (if b7GetNat u1 j then b7FlipBit (b7UnitNat j) p1 else b7UnitNat j) :: acc
    add1 0 (add1 1 (add1 2 (add1 3 (add1 4 (add1 5 (add1 6 []))))))
  else
    let p2 := (minBit7 u2).val
    let u1p2 := b7GetNat u1 p2
    let add2 (j : Nat) (acc : List B7) : List B7 :=
      if j == p1 || j == p2 then acc
      else
        let u2j := b7GetNat u2 j
        let v := if u2j then b7FlipBit (b7UnitNat j) p2 else b7UnitNat j
        let c := xor (b7GetNat u1 j) (u2j && u1p2)
        (if c then b7FlipBit v p1 else v) :: acc
    add2 0 (add2 1 (add2 2 (add2 3 (add2 4 (add2 5 (add2 6 []))))))

def checkKerWitness7 (u1 u2 : B7) : Bool :=
  match findTripleInList tr7Tri3B7 (b7BasisKer2 u1 u2) with
  | none => false
  | some (v1, v2, v3) =>
    !b7Dot u1 v1 && !b7Dot u1 v2 && !b7Dot u1 v3 &&
    !b7Dot u2 v1 && !b7Dot u2 v2 && !b7Dot u2 v3 &&
    tr7Tri3B7 v1 v2 v3

theorem checkKerWitness7_sound (u1 u2 : B7) (h : checkKerWitness7 u1 u2 = true) :
    ∃ v1 v2 v3 : B7,
      b7Dot u1 v1 = false ∧ b7Dot u1 v2 = false ∧ b7Dot u1 v3 = false ∧
      b7Dot u2 v1 = false ∧ b7Dot u2 v2 = false ∧ b7Dot u2 v3 = false ∧
      tr7Tri3B7 v1 v2 v3 = true := by
  unfold checkKerWitness7 at h
  cases hf : findTripleInList tr7Tri3B7 (b7BasisKer2 u1 u2) with
  | none => rw [hf] at h; cases h
  | some t =>
    rcases t with ⟨v1, v2, v3⟩
    rw [hf] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨v1, v2, v3, h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2,
           h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem tr7_reps19_nonzero : reps19.all (fun r => !b7IsZero r) = true := by
  decide

theorem tr7_reps19_g1_verified :
    ∀ a0 a1 a2 a3 a4 a5 : Bool,
      reps19_g1.all (fun r1 => checkKerWitness7 r1 (insertFalseAt7 (minBit7 r1) a0 a1 a2 a3 a4 a5)) = true := by
  decide

theorem tr7_reps19_g2_verified :
    ∀ a0 a1 a2 a3 a4 a5 : Bool,
      reps19_g2.all (fun r1 => checkKerWitness7 r1 (insertFalseAt7 (minBit7 r1) a0 a1 a2 a3 a4 a5)) = true := by
  decide

theorem tr7_reps19_g3_verified :
    ∀ a0 a1 a2 a3 a4 a5 : Bool,
      reps19_g3.all (fun r1 => checkKerWitness7 r1 (insertFalseAt7 (minBit7 r1) a0 a1 a2 a3 a4 a5)) = true := by
  decide

theorem tr7_reps19_g4_verified :
    ∀ a0 a1 a2 a3 a4 a5 : Bool,
      reps19_g4.all (fun r1 => checkKerWitness7 r1 (insertFalseAt7 (minBit7 r1) a0 a1 a2 a3 a4 a5)) = true := by
  decide

theorem tr7_reps19_g5_verified :
    ∀ a0 a1 a2 a3 a4 a5 : Bool,
      reps19_g5.all (fun r1 => checkKerWitness7 r1 (insertFalseAt7 (minBit7 r1) a0 a1 a2 a3 a4 a5)) = true := by
  decide

/-- Kernel-verified codimension-3 check across all 19 Frobenius orbit representatives × 64 slices. -/
theorem tr7_reps19_all_verified :
    ∀ a0 a1 a2 a3 a4 a5 : Bool,
      reps19.all (fun r1 => checkKerWitness7 r1 (insertFalseAt7 (minBit7 r1) a0 a1 a2 a3 a4 a5)) = true := by
  intro a0 a1 a2 a3 a4 a5
  unfold reps19
  simp only [List.all_append, tr7_reps19_g1_verified, tr7_reps19_g2_verified,
             tr7_reps19_g3_verified, tr7_reps19_g4_verified, tr7_reps19_g5_verified,
             Bool.and_self]

theorem tr7_x7_cd3_ge_3 : HasCubicCodimGe tr7x7Fun 3 := by
  refine hasCubicCodimGe_3_of_ker_witness (by decide) tr7_x7_deg_and_deriv3.1 ?_
  intro u1 u2 hu1 _hu2
  have hnz1 : b7IsZero (bitsToB7 u1) = false := b7IsZero_false_of_exists u1 hu1
  obtain ⟨k, hk_mem⟩ := frob7T_hits_reps19 (bitsToB7 u1) hnz1
  let r1 := frob7TPow k (bitsToB7 u1)
  let w2 := frob7TPow k (bitsToB7 u2)
  have hr1_nz : b7IsZero r1 = false := by
    have hall := List.all_eq_true.mp tr7_reps19_nonzero r1 hk_mem
    cases hb : b7IsZero r1 <;> simp [hb] at hall ⊢
  let p1 := minBit7 r1
  have hr1_p1 : b7Get r1 p1 = true := b7Get_minBit7 r1 hr1_nz
  let w2' : B7 := if b7Get w2 p1 then b7Xor w2 r1 else w2
  have hw2'_p1 : b7Get w2' p1 = false := by
    dsimp only [w2']
    cases h : b7Get w2 p1
    · exact h
    · simp only [↓reduceIte]
      have hx : b7Get (b7Xor w2 r1) p1 = xor (b7Get w2 p1) (b7Get r1 p1) := by
        change b7ToBits (b7Xor w2 r1) p1 = _
        rw [b7ToBits_b7Xor]; rfl
      rw [hx, h, hr1_p1]; rfl
  obtain ⟨a0, a1, a2, a3, a4, a5, hw2'_eq⟩ := exists_insertFalseAt7 p1 w2' hw2'_p1
  have hchk : checkKerWitness7 r1 w2' = true := by
    rw [hw2'_eq]
    exact List.all_eq_true.mp (tr7_reps19_all_verified a0 a1 a2 a3 a4 a5) r1 hk_mem
  obtain ⟨v1, v2, v3, hr1, hr2, hr3, hw1, hw2, hw3, htri⟩ := checkKerWitness7_sound r1 w2' hchk
  have hdot_w2 : ∀ v : B7, b7Dot r1 v = false → b7Dot w2' v = false → b7Dot w2 v = false := by
    intro v hrv hwv
    dsimp only [w2'] at hwv
    cases h : b7Get w2 p1
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hwv; exact hwv
    · simp only [h, ↓reduceIte] at hwv
      rw [b7Dot_xor_left, hrv, bool_xor_false] at hwv
      exact hwv
  refine ⟨b7ToBits (frob7Pow k v1), b7ToBits (frob7Pow k v2), b7ToBits (frob7Pow k v3),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← b7ToBits_bitsToB7 u1, b7Dot_eq_xorSum, b7Dot_frob7Pow]; exact hr1
  · rw [← b7ToBits_bitsToB7 u1, b7Dot_eq_xorSum, b7Dot_frob7Pow]; exact hr2
  · rw [← b7ToBits_bitsToB7 u1, b7Dot_eq_xorSum, b7Dot_frob7Pow]; exact hr3
  · rw [← b7ToBits_bitsToB7 u2, b7Dot_eq_xorSum, b7Dot_frob7Pow]; exact hdot_w2 v1 hr1 hw1
  · rw [← b7ToBits_bitsToB7 u2, b7Dot_eq_xorSum, b7Dot_frob7Pow]; exact hdot_w2 v2 hr2 hw2
  · rw [← b7ToBits_bitsToB7 u2, b7Dot_eq_xorSum, b7Dot_frob7Pow]; exact hdot_w2 v3 hr3 hw3
  · have hz : zeroBit 7 = b7ToBits (frob7Pow k b7Zero) := by
      rw [frob7Pow_zero]; funext i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
    rw [hz, dirDeriv3_tr7_frob7Pow, tr7_x7_deg_and_deriv3.2, ← tr7Tri3B7_eq_evalTri3]
    exact htri

/-- Exact multiplicative complexity lower bound for `Tr_{F_{2^7}/F_2}(x^7)`: `MC ≥ 5`. -/
theorem tr7_x7_mc_ge_5 : ¬ HasMC (fun _ : Fin 1 => tr7x7Fun) 4 :=
  mc_ge_cd3_add_two (by decide) tr7_x7_deg_and_deriv3.1 tr7_x7_cd3_ge_3

/-! ## Section 7: Exact Dickson / Symplectic `F_2` Count -/

/-- Exact `F_2` inner product `∑_{t < h} u_t v_t (mod 2)` (the rank-`2h` Dickson form `D_h(u, v)`). -/
def symplecticInner {h : Nat} (u v : BitString h) : Bool :=
  xorSum h (fun t => u t && v t)

/-- Exact count of pairs `(u, v) : BitString h × BitString h` with `symplecticInner u v = true`. -/
def symplecticTrueCount (h : Nat) : Nat :=
  finSum (2 ^ h) (fun iu => finSum (2 ^ h) (fun iv =>
    if symplecticInner (decodeBits iu) (decodeBits iv) then 1 else 0))

theorem finSum_cast {M N : Nat} (h : M = N) (F : Fin M → Nat) :
    finSum M F = finSum N (fun i => F ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem finSum_two_mul : ∀ (M : Nat) (F : Fin (2 * M) → Nat),
    finSum (2 * M) F =
      finSum M (fun i => F ⟨2 * i.val, by omega⟩) +
      finSum M (fun i => F ⟨2 * i.val + 1, by omega⟩)
  | 0, _ => rfl
  | M + 1, F => by
    change (finSum (2 * M) (fun k => F ⟨k.val, by omega⟩) + F ⟨2 * M, by omega⟩) +
           F ⟨2 * M + 1, by omega⟩ = _
    rw [finSum_two_mul M (fun k => F ⟨k.val, by omega⟩)]
    simp only [finSum]
    omega

theorem finSum_pow2_succ (h : Nat) (F : Fin (2 ^ (h + 1)) → Nat) :
    finSum (2 ^ (h + 1)) F =
      finSum (2 ^ h) (fun i => F ⟨2 * i.val, by rw [Nat.pow_succ]; omega⟩) +
      finSum (2 ^ h) (fun i => F ⟨2 * i.val + 1, by rw [Nat.pow_succ]; omega⟩) := by
  have heq : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ]; omega
  rw [finSum_cast heq F, finSum_two_mul (2 ^ h)]

theorem decodeBits_succ_even {h : Nat} (i : Fin (2 ^ h)) :
    decodeBits (n := h + 1) ⟨2 * i.val, by rw [Nat.pow_succ]; omega⟩ ⟨0, Nat.zero_lt_succ h⟩ = false ∧
    (fun t : Fin h => decodeBits (n := h + 1) ⟨2 * i.val, by rw [Nat.pow_succ]; omega⟩
      ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩) = decodeBits i := by
  refine ⟨?_, ?_⟩
  · simp only [decodeBits, bitAt_zero]
    have hm : (2 * i.val) % 2 = 0 := by omega
    simp [hm]
  · funext t
    simp only [decodeBits]
    have hd : (⟨(2 * i.val) / 2, by omega⟩ : Fin (2 ^ h)) = i := Fin.ext (by dsimp only; omega)
    exact congrFun (congrArg (decodeBits (n := h)) hd) t

theorem decodeBits_succ_odd {h : Nat} (i : Fin (2 ^ h)) :
    decodeBits (n := h + 1) ⟨2 * i.val + 1, by rw [Nat.pow_succ]; omega⟩ ⟨0, Nat.zero_lt_succ h⟩ = true ∧
    (fun t : Fin h => decodeBits (n := h + 1) ⟨2 * i.val + 1, by rw [Nat.pow_succ]; omega⟩
      ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩) = decodeBits i := by
  refine ⟨?_, ?_⟩
  · simp only [decodeBits, bitAt_zero]
    have hm : (2 * i.val + 1) % 2 = 1 := by omega
    simp [hm]
  · funext t
    simp only [decodeBits]
    have hd : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin (2 ^ h)) = i := Fin.ext (by dsimp only; omega)
    exact congrFun (congrArg (decodeBits (n := h)) hd) t

theorem symplecticInner_succ {h : Nat} (u v : BitString (h + 1)) :
    symplecticInner u v =
      xor (u ⟨0, Nat.zero_lt_succ h⟩ && v ⟨0, Nat.zero_lt_succ h⟩)
          (symplecticInner (fun t => u ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)
                           (fun t => v ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)) :=
  xorSum_succ_front h (fun t => u t && v t)

theorem symplecticTrueCount_succ (h : Nat) :
    symplecticTrueCount (h + 1) = 2 * symplecticTrueCount h + 2 ^ (2 * h) := by
  change finSum (2 ^ (h + 1)) (fun iu => finSum (2 ^ (h + 1)) (fun iv =>
    if symplecticInner (decodeBits iu) (decodeBits iv) then 1 else 0)) =
    2 * symplecticTrueCount h + 2 ^ (2 * h)
  rw [finSum_pow2_succ h]
  have hinner : ∀ (iu : Fin (2 ^ (h + 1))),
      finSum (2 ^ (h + 1)) (fun iv => if symplecticInner (decodeBits iu) (decodeBits iv) then 1 else 0) =
        finSum (2 ^ h) (fun jv =>
          if symplecticInner (decodeBits iu) (decodeBits (n := h + 1) ⟨2 * jv.val, by rw [Nat.pow_succ]; omega⟩)
          then 1 else 0) +
        finSum (2 ^ h) (fun jv =>
          if symplecticInner (decodeBits iu) (decodeBits (n := h + 1) ⟨2 * jv.val + 1, by rw [Nat.pow_succ]; omega⟩)
          then 1 else 0) :=
    fun iu => finSum_pow2_succ h _
  have h1 : finSum (2 ^ h) (fun iu =>
      finSum (2 ^ (h + 1)) (fun iv =>
        if symplecticInner (decodeBits (n := h + 1) ⟨2 * iu.val, by rw [Nat.pow_succ]; omega⟩) (decodeBits iv)
        then 1 else 0)) = 2 * symplecticTrueCount h := by
    have hsplit : finSum (2 ^ h) (fun iu =>
        finSum (2 ^ (h + 1)) (fun iv =>
          if symplecticInner (decodeBits (n := h + 1) ⟨2 * iu.val, by rw [Nat.pow_succ]; omega⟩) (decodeBits iv)
          then 1 else 0)) =
        finSum (2 ^ h) (fun iu =>
          finSum (2 ^ h) (fun jv => if symplecticInner (decodeBits iu) (decodeBits jv) then 1 else 0) +
          finSum (2 ^ h) (fun jv => if symplecticInner (decodeBits iu) (decodeBits jv) then 1 else 0)) := by
      apply finSum_congr; intro iu
      rw [hinner]
      congr 1
      · apply finSum_congr; intro jv
        rw [symplecticInner_succ, (decodeBits_succ_even iu).1, (decodeBits_succ_even iu).2,
            (decodeBits_succ_even jv).2, bool_false_and, bool_false_xor]
      · apply finSum_congr; intro jv
        rw [symplecticInner_succ, (decodeBits_succ_even iu).1, (decodeBits_succ_even iu).2,
            (decodeBits_succ_odd jv).2, bool_false_and, bool_false_xor]
    rw [hsplit, finSum_add]
    unfold symplecticTrueCount
    omega
  have hcomp : finSum (2 ^ h) (fun iu =>
      finSum (2 ^ h) (fun jv => if !symplecticInner (decodeBits iu) (decodeBits jv) then 1 else 0)) +
      symplecticTrueCount h = 2 ^ (2 * h) := by
    unfold symplecticTrueCount
    rw [← finSum_add]
    have hsum1 : finSum (2 ^ h) (fun iu =>
        finSum (2 ^ h) (fun jv => if !symplecticInner (decodeBits iu) (decodeBits jv) then 1 else 0) +
        finSum (2 ^ h) (fun jv => if symplecticInner (decodeBits iu) (decodeBits jv) then 1 else 0)) =
        finSum (2 ^ h) (fun _ => 2 ^ h) := by
      apply finSum_congr; intro iu
      rw [← finSum_add]
      have hrow : finSum (2 ^ h) (fun jv =>
          (if !symplecticInner (decodeBits iu) (decodeBits jv) then 1 else 0) +
          (if symplecticInner (decodeBits iu) (decodeBits jv) then 1 else 0)) =
          finSum (2 ^ h) (fun _ => 1) := by
        apply finSum_congr; intro jv
        cases symplecticInner (decodeBits iu) (decodeBits jv) <;> rfl
      rw [hrow, finSum_const, Nat.mul_one]
    rw [hsum1, finSum_const, ← Nat.pow_add]
    have h2h : h + h = 2 * h := by omega
    rw [h2h]
  have h2 : finSum (2 ^ h) (fun iu =>
      finSum (2 ^ (h + 1)) (fun iv =>
        if symplecticInner (decodeBits (n := h + 1) ⟨2 * iu.val + 1, by rw [Nat.pow_succ]; omega⟩) (decodeBits iv)
        then 1 else 0)) + symplecticTrueCount h = symplecticTrueCount h + 2 ^ (2 * h) := by
    have hsplit : finSum (2 ^ h) (fun iu =>
        finSum (2 ^ (h + 1)) (fun iv =>
          if symplecticInner (decodeBits (n := h + 1) ⟨2 * iu.val + 1, by rw [Nat.pow_succ]; omega⟩) (decodeBits iv)
          then 1 else 0)) =
        symplecticTrueCount h +
        finSum (2 ^ h) (fun iu =>
          finSum (2 ^ h) (fun jv => if !symplecticInner (decodeBits iu) (decodeBits jv) then 1 else 0)) := by
      unfold symplecticTrueCount
      rw [← finSum_add]
      apply finSum_congr; intro iu
      rw [hinner]
      congr 1
      · apply finSum_congr; intro jv
        rw [symplecticInner_succ, (decodeBits_succ_odd iu).1, (decodeBits_succ_odd iu).2,
            (decodeBits_succ_even jv).1, (decodeBits_succ_even jv).2, bool_and_false, bool_false_xor]
      · apply finSum_congr; intro jv
        rw [symplecticInner_succ, (decodeBits_succ_odd iu).1, (decodeBits_succ_odd iu).2,
            (decodeBits_succ_odd jv).1, (decodeBits_succ_odd jv).2]
        cases symplecticInner (decodeBits iu) (decodeBits jv) <;> rfl
    rw [hsplit]
    omega
  rw [h1]
  omega

theorem dickson_symplectic_f2_count_double (h : Nat) :
    2 * symplecticTrueCount h + 2 ^ h = 2 ^ (2 * h) := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [symplecticTrueCount_succ]
    have hp1 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ]; omega
    have hp2 : 2 ^ (2 * (h + 1)) = 4 * 2 ^ (2 * h) := by
      have heq : 2 * (h + 1) = 2 * h + 2 := by omega
      rw [heq, Nat.pow_add]
      change 2 ^ (2 * h) * 4 = 4 * 2 ^ (2 * h)
      omega
    omega

/-- Exact Dickson/symplectic `F_2` count (additive form):
    `symplecticTrueCount (h + 1) + 2 ^ h = 2 ^ (2 * h + 1)`. -/
theorem dickson_symplectic_f2_count_add (h : Nat) :
    symplecticTrueCount (h + 1) + 2 ^ h = 2 ^ (2 * h + 1) := by
  have hd := dickson_symplectic_f2_count_double (h + 1)
  have hp1 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ]; omega
  have hp2 : 2 ^ (2 * (h + 1)) = 2 * 2 ^ (2 * h + 1) := by
    have heq : 2 * (h + 1) = (2 * h + 1) + 1 := by omega
    rw [heq, Nat.pow_succ]; omega
  omega

/-- Exact Dickson/symplectic `F_2` count:
    `symplecticTrueCount (h + 1) = 2 ^ (2 * h + 1) - 2 ^ h`. -/
theorem dickson_symplectic_f2_count (h : Nat) :
    symplecticTrueCount (h + 1) = 2 ^ (2 * h + 1) - 2 ^ h := by
  have hadd := dickson_symplectic_f2_count_add h
  omega

end QuadraticRigidity.CubicRigidity
