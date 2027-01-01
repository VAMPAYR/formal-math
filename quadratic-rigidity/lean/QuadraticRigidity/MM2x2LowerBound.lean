import QuadraticRigidity.Prelims
import QuadraticRigidity.BoolCircuit
import QuadraticRigidity.DicksonAndQuad
import QuadraticRigidity.MM2x2CertData

/-!
# Exact Arbitrary-Depth Multiplicative Complexity of `2 × 2` Binary Matrix Multiplication (`MC(MM_2x2) = 7`)

Machine-checked proof in core Lean 4 (`v4.28.0`, `Init` only, zero Mathlib,
zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms) establishing that NO
arbitrary-depth Boolean XOR-AND-1 circuit with 6 AND gates can compute `2 × 2` matrix
multiplication over `F_2`, matching Strassen's 7-AND upper bound exactly:

  `mm2x2_mc_eq_7 : HasMC mm2x2Spec 7 ∧ ¬ HasMC mm2x2Spec 6`

## Proof Architecture
1. **Section 1 (Universal `F_2` Quadratic & Rank Primitives):**
   - `mc_ge_of_linIndepModAffine`: `k + 1` outputs linearly independent mod affine require `> k` ANDs.
   - `alt4_pfaffian_rank_ge_4` & `not_hasF2Factor2_of_pfaffian`: Any `4×4` alternating `F_2` matrix
     with non-vanishing Pfaffian `a*f ⊕ b*e ⊕ c*d = 1` satisfies `M * M_adj = I_4`, hence rank `≥ 4 > 2`.
   - `linIndepModAffine_of_inv_submatrix` & `mc_gt_of_altMat_rigidity`: Direct bridge from
     alternating-matrix witnesses to `mc_gt_of_dual_blocks_altMat_rank2`.
   - `quad_polarize`, `mc_quad_shift_invariant`, `hyperplaneMap`, `altMat_hyperplaneMap`:
     Exact bilinear polarization, affine-shift invariance (`b = true ↔ b = false`), and
     closed-form alternating matrix restriction under `hyperplaneMap n L b`.
2. **Section 2 (Kernel-Fast Proof-by-Reflection Verifier):**
   - Materialized `Alt7`/`Alt6`/`Alt5` alternating forms with O(1) `Ix7`/`Ix6`/`Ix5` dispatch.
   - Single-pass `BinTree` reflection checkers `checkTreeL2`, `checkTreeL3` and soundness theorems.
3. **Section 3 (`MM_2x2` Specification & Strassen 7-AND Witness):**
   - `mm2x2Spec`, `strassenCircuit`, `mm2x2_mc_le_7`.
4. **Section 4 (`2 × 3` Minors Exact Bound `MC = 5`):**
   - `minors2x3Spec`, `minors_2x3_mc_le_5`, `minors_2x3_mc_ge_5`, `minors_2x3_mc_eq_5`
     (63/63 `L3` rigidity certificates + `252` `4×4` Pfaffian proofs).
5. **Section 5 (All Six Orbit Lower Bounds `orbit0_mc_ge_6 .. orbit5_mc_ge_6`):**
   - Orbit 0 (`A00`): Double `mc_nonlinear_var_elim` (`B00`, `B01`) + `A10 = 0` → 4-dim floor.
   - Orbit 1 (`A01 ⊕ A10`): 124/127 rigid, survivors `{2, 3, 6}` contain zero 2-flats.
   - Orbit 2 (`A00 ⊕ B00`): 124/127 rigid, unique 2-flat `{2, 32, 34}` killed at `L2 = 2` via
     double `mc_nonlinear_var_elim` (`B10`, `B11`) + `A11 = 0` → 3-dim floor.
   - Orbit 3 (`A01 ⊕ B00`): 124/127 rigid, unique 2-flat `{2, 33, 35}` killed at `L2 = 33` via
     exact coordinate-permutation equivalence to `minors2x3Spec` (`minors_2x3_mc_ge_5`).
   - Orbits 4 & 5 (`A01 ⊕ A10 ⊕ B00`, `A01 ⊕ A10 ⊕ B01 ⊕ B10`): 127/127 rigid.
6. **Section 6 (`Aut(MM_2x2)` Order-432 Reduction & Flagship `mm2x2_mc_eq_7`):**
   - Full `GL_2(2) × GL_2(2) × GL_2(2) ⋊ Z_2` equivariance, 255/255 orbit mapping reflection,
     constant-shift invariance `∀ L ≠ 0, ∀ b, ¬ HasMC (restrictMM2x2 L b) 5`,
     and `mm2x2_mc_ge_7`, `mm2x2_mc_eq_7`.
7. **Section 7 (Bonus Exact Corollaries):**
   - `gf4_mc_eq_3` (`GF(2^2)` multiplication) and `mul3_mc_eq_6` (3-bit polynomial multiplication).
-/

namespace QuadraticRigidity.MM2x2LowerBound

open QuadraticRigidity.Prelims
open QuadraticRigidity.BoolCircuit
open QuadraticRigidity.DicksonAndQuad
open QuadraticRigidity.MM2x2CertData

/-! ## Section 1: Universal `F_2` Quadratic, Pfaffian, Linear-Independence, and Hyperplane Lemmas -/

/-- Convenience: any `k + 1` Boolean functions linearly independent modulo affine functions
    cannot be computed by any `k`-AND arbitrary-depth circuit (`MC(F) ≥ k + 1`). -/
theorem mc_ge_of_linIndepModAffine {n k : Nat} {F : Fin (k + 1) → BitString n → Bool}
    (hIndep : LinIndepModAffine F) : ¬ HasMC F k := by
  rintro ⟨C, hC⟩
  let MT : F2Matrix k (k + 1) := fun j r => (C.outputs r).oGate j
  have hpow : 2 ^ k < 2 ^ (k + 1) := two_pow_lt_two_pow (Nat.lt_succ_self k)
  let c : Fin (2 ^ (k + 1)) → Fin (2 ^ k) := fun idx => encodeBits (mulVec MT (decodeBits idx))
  obtain ⟨k1, k2, hne, hcoll⟩ := pigeonhole_compression_collision hpow c
  have hMT_eq : mulVec MT (decodeBits k1) = mulVec MT (decodeBits k2) := encodeBits_injective hcoll
  let w : BitString (k + 1) := xorVec (decodeBits k1) (decodeBits k2)
  have hker : ∀ j : Fin k, mulVec MT w j = false := by
    intro j
    unfold mulVec w xorVec
    rw [dotProd_xor_right]
    have hj := congrFun hMT_eq j
    unfold mulVec at hj
    rw [hj, bool_xor_self]
  have haff : IsAffine (fun x => xorSum (k + 1) (fun r => w r && F r x)) := by
    refine ⟨xorSum (k + 1) (fun r => w r && (C.outputs r).oConst),
            fun i => xorSum (k + 1) (fun r => w r && (C.outputs r).oIn i), fun x => ?_⟩
    dsimp only
    have hF : xorSum (k + 1) (fun r => w r && F r x) =
        xorSum (k + 1) (fun r => w r && evalCircuit C x r) := by
      apply xorSum_congr; intro r; rw [hC x r]
    rw [hF]
    unfold evalCircuit
    dsimp only
    have hsplit : xorSum (k + 1) (fun r => w r &&
        xor (C.outputs r).oConst
            (xor (xorSum n (fun i => (C.outputs r).oIn i && x i))
                 (xorSum k (fun j => (C.outputs r).oGate j && evalGates C x j)))) =
        xor (xor (xorSum (k + 1) (fun r => w r && (C.outputs r).oConst))
                 (xorSum (k + 1) (fun r => w r && xorSum n (fun i => (C.outputs r).oIn i && x i))))
            (xorSum (k + 1) (fun r => w r && xorSum k (fun j => (C.outputs r).oGate j && evalGates C x j))) := by
      rw [← xorSum_xor, ← xorSum_xor]
      apply xorSum_congr; intro r
      rw [bool_and_xor_left, bool_and_xor_left, bool_xor_assoc]
    rw [hsplit]
    have h1 : xorSum (k + 1) (fun r => w r && xorSum n (fun i => (C.outputs r).oIn i && x i)) =
        xorSum n (fun i => xorSum (k + 1) (fun r => w r && (C.outputs r).oIn i) && x i) := by
      have ha : xorSum (k + 1) (fun r => w r && xorSum n (fun i => (C.outputs r).oIn i && x i)) =
          xorSum (k + 1) (fun r => xorSum n (fun i => (w r && (C.outputs r).oIn i) && x i)) := by
        apply xorSum_congr; intro r
        rw [← xorSum_and_left]
        apply xorSum_congr; intro i
        exact (bool_and_assoc _ _ _).symm
      rw [ha, xorSum_swap]
      apply xorSum_congr; intro i
      exact xorSum_and_right (k + 1) (fun r => w r && (C.outputs r).oIn i) (x i)
    have h2 : xorSum (k + 1) (fun r => w r && xorSum k (fun j => (C.outputs r).oGate j && evalGates C x j)) =
        xorSum k (fun j => mulVec MT w j && evalGates C x j) := by
      have hb : xorSum (k + 1) (fun r => w r && xorSum k (fun j => (C.outputs r).oGate j && evalGates C x j)) =
          xorSum (k + 1) (fun r => xorSum k (fun j => ((C.outputs r).oGate j && w r) && evalGates C x j)) := by
        apply xorSum_congr; intro r
        rw [← xorSum_and_left]
        apply xorSum_congr; intro j
        rw [← bool_and_assoc, bool_and_comm (w r) ((C.outputs r).oGate j)]
      rw [hb, xorSum_swap]
      apply xorSum_congr; intro j
      exact xorSum_and_right (k + 1) (fun r => (C.outputs r).oGate j && w r) (evalGates C x j)
    have h2z : xorSum k (fun j => mulVec MT w j && evalGates C x j) = false := by
      refine Eq.trans (xorSum_congr ?_) (xorSum_zero k)
      intro j; rw [hker j]; rfl
    rw [h1, h2, h2z, bool_xor_false]
  have hw0 := hIndep w haff
  have hdec : decodeBits k1 = decodeBits k2 := by
    funext r
    have hr := hw0 r
    dsimp only [w, xorVec] at hr
    cases h1 : decodeBits k1 r <;> cases h2 : decodeBits k2 r <;> simp [h1, h2] at hr ⊢
  apply hne
  rw [← encodeBits_decodeBits k1, ← encodeBits_decodeBits k2, hdec]

/-- `4 × 4` Pfaffian over `F_2`: `a*f ⊕ b*e ⊕ c*d`. -/
def pf4 (a b c d e f : Bool) : Bool :=
  xor (xor (a && f) (b && e)) (c && d)

/-- Generic `4 × 4` alternating `F_2` matrix determined by its 6 strictly-upper entries. -/
def alt4Mat (a b c d e f : Bool) : F2Matrix 4 4 := fun i j =>
  match i.val, j.val with
  | 0, 1 => a | 0, 2 => b | 0, 3 => c
  | 1, 0 => a | 1, 2 => d | 1, 3 => e
  | 2, 0 => b | 2, 1 => d | 2, 3 => f
  | 3, 0 => c | 3, 1 => e | 3, 2 => f
  | _, _ => false

/-- Pfaffian adjugate of `alt4Mat a b c d e f`, satisfying `M_adj * M = pf4(M) * I_4`. -/
def alt4Adj (a b c d e f : Bool) : F2Matrix 4 4 := fun i j =>
  match i.val, j.val with
  | 0, 1 => f | 0, 2 => e | 0, 3 => d
  | 1, 0 => f | 1, 2 => c | 1, 3 => b
  | 2, 0 => e | 2, 1 => c | 2, 3 => a
  | 3, 0 => d | 3, 1 => b | 3, 2 => a
  | _, _ => false

theorem alt4_adj_mul_eq_id :
    ∀ (a b c d e f : Bool), pf4 a b c d e f = true →
      ∀ i j : Fin 4,
        xorSum 4 (fun k => alt4Adj a b c d e f i k && alt4Mat a b c d e f k j) = decide (i = j) := by
  decide

/-- Any `4 × 4` alternating `F_2` matrix with `pf4 = true` has `F_2`-rank at least `4`. -/
theorem alt4_pfaffian_rank_ge_4 {M : F2Matrix 4 4}
    (hdiag : ∀ i : Fin 4, M i i = false)
    (hsymm : ∀ i j : Fin 4, M i j = M j i)
    (hpf : pf4 (M ⟨0, by omega⟩ ⟨1, by omega⟩) (M ⟨0, by omega⟩ ⟨2, by omega⟩)
               (M ⟨0, by omega⟩ ⟨3, by omega⟩) (M ⟨1, by omega⟩ ⟨2, by omega⟩)
               (M ⟨1, by omega⟩ ⟨3, by omega⟩) (M ⟨2, by omega⟩ ⟨3, by omega⟩) = true)
    {r : Nat} (hfac : HasF2Factor M r) : 4 ≤ r := by
  let a := M ⟨0, by omega⟩ ⟨1, by omega⟩
  let b := M ⟨0, by omega⟩ ⟨2, by omega⟩
  let c := M ⟨0, by omega⟩ ⟨3, by omega⟩
  let d := M ⟨1, by omega⟩ ⟨2, by omega⟩
  let e := M ⟨1, by omega⟩ ⟨3, by omega⟩
  let f := M ⟨2, by omega⟩ ⟨3, by omega⟩
  have hMeq : M = alt4Mat a b c d e f := by
    funext ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => exact hdiag ⟨0, by omega⟩
    | 0, 1 => rfl
    | 0, 2 => rfl
    | 0, 3 => rfl
    | 1, 0 => exact hsymm ⟨1, by omega⟩ ⟨0, by omega⟩
    | 1, 1 => exact hdiag ⟨1, by omega⟩
    | 1, 2 => rfl
    | 1, 3 => rfl
    | 2, 0 => exact hsymm ⟨2, by omega⟩ ⟨0, by omega⟩
    | 2, 1 => exact hsymm ⟨2, by omega⟩ ⟨1, by omega⟩
    | 2, 2 => exact hdiag ⟨2, by omega⟩
    | 2, 3 => rfl
    | 3, 0 => exact hsymm ⟨3, by omega⟩ ⟨0, by omega⟩
    | 3, 1 => exact hsymm ⟨3, by omega⟩ ⟨1, by omega⟩
    | 3, 2 => exact hsymm ⟨3, by omega⟩ ⟨2, by omega⟩
    | 3, 3 => exact hdiag ⟨3, by omega⟩
  rw [hMeq] at hfac
  apply f2_factor_injective_le hfac
  intro x y hxy
  have hinv := alt4_adj_mul_eq_id a b c d e f hpf
  have hmul : ∀ z : BitString 4, mulVec (alt4Adj a b c d e f) (mulVec (alt4Mat a b c d e f) z) = z := by
    intro z
    have hfacId : ∀ i j : Fin 4, permMatrix (finPermId 4) i j =
        xorSum 4 (fun k => alt4Adj a b c d e f i k && alt4Mat a b c d e f k j) := by
      intro i j
      rw [hinv i j]
      unfold permMatrix finPermId
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    have h := f2_factor_mulVec_factors (alt4Adj a b c d e f) (alt4Mat a b c d e f) hfacId z
    rw [← h]
    funext i
    rw [mulVec_permMatrix]
    rfl
  rw [← hmul x, ← hmul y, hxy]

/-- Any alternating `n × n` matrix over `F_2` containing a `4 × 4` principal minor with
    non-vanishing Pfaffian cannot admit a rank-2 factorization (`¬ HasF2Factor A 2`). -/
theorem not_hasF2Factor2_of_pfaffian {n : Nat} {A : F2Matrix n n}
    (hdiag : ∀ i : Fin n, A i i = false)
    (hsymm : ∀ i j : Fin n, A i j = A j i)
    (v0 v1 v2 v3 : Fin n)
    (hpf : pf4 (A v0 v1) (A v0 v2) (A v0 v3) (A v1 v2) (A v1 v3) (A v2 v3) = true) :
    ¬ HasF2Factor A 2 := by
  intro hfac
  let idx : Fin 4 → Fin n := fun t =>
    match t.val with
    | 0 => v0
    | 1 => v1
    | 2 => v2
    | _ => v3
  have hsub := f2_factor_submatrix hfac idx idx
  have hge := alt4_pfaffian_rank_ge_4
    (fun i => hdiag (idx i)) (fun i j => hsymm (idx i) (idx j)) hpf hsub
  omega

theorem altMat_combQuadPoly {n m : Nat} (w : Fin m → Bool) (Q : Fin m → QuadPoly n) (i j : Fin n) :
    altMat (combQuadPoly w Q) i j = xorSum m (fun r => w r && altMat (Q r) i j) := by
  unfold altMat combQuadPoly
  dsimp only
  by_cases h1 : i.val < j.val
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : j.val < i.val
    · simp only [h1, h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]
      exact (Eq.trans (xorSum_congr (fun r => bool_and_false (w r))) (xorSum_zero m)).symm

/-- Invertible `m × m` quadratic-coordinate submatrix certifies `LinIndepModAffine`. -/
theorem linIndepModAffine_of_inv_submatrix {n m : Nat}
    (A : Fin m → F2Matrix n n)
    (pi qi : Fin m → Fin n) (inv : F2Matrix m m)
    (hinv : ∀ r b : Fin m, xorSum m (fun a => A r (pi a) (qi a) && inv a b) = decide (r = b))
    {F : Fin m → BitString n → Bool}
    (hQuad : ∀ r : Fin m, ∃ Q : QuadPoly n, (∀ x, F r x = evalQuad Q x) ∧ altMat Q = A r) :
    LinIndepModAffine F := by
  intro w haff b
  let Q : Fin m → QuadPoly n := fun r => Classical.choose (hQuad r)
  have hQ_eval : ∀ r x, F r x = evalQuad (Q r) x := fun r => (Classical.choose_spec (hQuad r)).1
  have hQ_alt : ∀ r, altMat (Q r) = A r := fun r => (Classical.choose_spec (hQuad r)).2
  have hcomb_eq : ∀ x, xorSum m (fun r => w r && F r x) = evalQuad (combQuadPoly w Q) x := by
    intro x
    rw [evalQuad_combQuadPoly]
    apply xorSum_congr; intro r; rw [hQ_eval r x]
  have hcomb_aff : IsAffine (evalQuad (combQuadPoly w Q)) := by
    obtain ⟨c, a, hca⟩ := haff
    exact ⟨c, a, fun x => (hcomb_eq x).symm.trans (hca x)⟩
  have hzero_alt : ∀ i j : Fin n, xorSum m (fun r => w r && A r i j) = false := by
    intro i j
    have h2 := deriv1_deriv1_affine hcomb_aff j i (zeroBit n)
    rw [evalQuad_secondDeriv, altMat_combQuadPoly] at h2
    have hcongr : xorSum m (fun r => w r && A r i j) = xorSum m (fun r => w r && altMat (Q r) i j) := by
      apply xorSum_congr; intro r; rw [hQ_alt r]
    rw [hcongr]
    exact h2
  have hwb : w b = xorSum m (fun r => w r && decide (r = b)) := by
    have hc : xorSum m (fun r => w r && decide (r = b)) = xorSum m (fun r => decide (r = b) && w r) := by
      apply xorSum_congr; intro r; exact bool_and_comm _ _
    rw [hc, xorSum_decide_eq b w]
  rw [hwb]
  have hsub : xorSum m (fun r => w r && decide (r = b)) =
      xorSum m (fun r => w r && xorSum m (fun a => A r (pi a) (qi a) && inv a b)) := by
    apply xorSum_congr; intro r; rw [hinv r b]
  rw [hsub]
  have hswap : xorSum m (fun r => w r && xorSum m (fun a => A r (pi a) (qi a) && inv a b)) =
      xorSum m (fun a => xorSum m (fun r => w r && A r (pi a) (qi a)) && inv a b) := by
    have ha : xorSum m (fun r => w r && xorSum m (fun a => A r (pi a) (qi a) && inv a b)) =
        xorSum m (fun r => xorSum m (fun a => (w r && A r (pi a) (qi a)) && inv a b)) := by
      apply xorSum_congr; intro r
      rw [← xorSum_and_left]
      apply xorSum_congr; intro a
      exact (bool_and_assoc _ _ _).symm
    rw [ha, xorSum_swap]
    apply xorSum_congr; intro a
    exact xorSum_and_right m (fun r => w r && A r (pi a) (qi a)) (inv a b)
  rw [hswap]
  refine Eq.trans (xorSum_congr ?_) (xorSum_zero m)
  intro a
  rw [hzero_alt (pi a) (qi a), bool_false_and]

/-- Direct alternating-matrix rigidity lower bound (`MC(F) ≥ m + 1`) calling
    `mc_gt_of_dual_blocks_altMat_rank2`. -/
theorem mc_gt_of_altMat_rigidity {n m : Nat} {F : Fin m → BitString n → Bool}
    (A : Fin m → F2Matrix n n)
    (hQuad : ∀ r : Fin m, ∃ Q : QuadPoly n, (∀ x, F r x = evalQuad Q x) ∧ altMat Q = A r)
    (hIndep : LinIndepModAffine F)
    (u : Fin m → Bool) (hu : ∃ r0 : Fin m, u r0 = true)
    (hblock : ∀ w : Fin m → Bool,
      xorSum m (fun r => u r && w r) = true →
      ¬ HasF2Factor (fun i j => xorSum m (fun r => w r && A r i j)) 2) :
    ¬ HasMC F m := by
  let Q : Fin m → QuadPoly n := fun r => Classical.choose (hQuad r)
  have hQ_eval : ∀ r x, F r x = evalQuad (Q r) x := fun r => (Classical.choose_spec (hQuad r)).1
  have hQ_alt : ∀ r, altMat (Q r) = A r := fun r => (Classical.choose_spec (hQuad r)).2
  have hFeq : F = (fun r => evalQuad (Q r)) := by
    funext r x; exact hQ_eval r x
  rw [hFeq]
  rw [hFeq] at hIndep
  apply mc_gt_of_dual_blocks_altMat_rank2 Q hIndep u hu
  intro w hw hfac
  apply hblock w hw
  have halt_eq : (fun i j => xorSum m (fun r => w r && A r i j)) = altMat (combQuadPoly w Q) := by
    funext i j
    rw [altMat_combQuadPoly]
    apply xorSum_congr; intro r; rw [hQ_alt r]
  rw [halt_eq]
  exact hfac

/-- Exact bilinear polarization identity for any `QuadPoly n` over `F_2`. -/
theorem quad_polarize {n : Nat} (Q : QuadPoly n) (x u v : BitString n) :
    xor (xor (evalQuad Q (xorVec x (xorVec u v))) (evalQuad Q (xorVec x u)))
        (xor (evalQuad Q (xorVec x v)) (evalQuad Q x)) =
    xorSum n (fun i => xorSum n (fun j => altMat Q i j && (u i && v j))) := by
  unfold evalQuad xorVec
  have hfour : ∀ (c l1 l2 l3 l4 q1 q2 q3 q4 : Bool),
      xor (xor (xor c (xor l1 q1)) (xor c (xor l2 q2)))
          (xor (xor c (xor l3 q3)) (xor c (xor l4 q4))) =
      xor (xor (xor l1 l2) (xor l3 l4)) (xor (xor q1 q2) (xor q3 q4)) := by
    decide
  rw [hfour]
  have hlin :
      xor (xor (xorSum n (fun i => Q.lin i && xor (x i) (xor (u i) (v i))))
               (xorSum n (fun i => Q.lin i && xor (x i) (u i))))
          (xor (xorSum n (fun i => Q.lin i && xor (x i) (v i)))
               (xorSum n (fun i => Q.lin i && x i))) = false := by
    rw [← xorSum_xor, ← xorSum_xor, ← xorSum_xor]
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
    intro i
    generalize Q.lin i = li; generalize x i = xi; generalize u i = ui; generalize v i = vi
    cases li <;> cases xi <;> cases ui <;> cases vi <;> rfl
  rw [hlin, bool_false_xor]
  rw [← xorSum_xor, ← xorSum_xor, ← xorSum_xor]
  have hq :
      xorSum n (fun i =>
        xor (xor (xorSum n (fun j => if i.val < j.val then Q.quad i j && (xor (x i) (xor (u i) (v i)) && xor (x j) (xor (u j) (v j))) else false))
                 (xorSum n (fun j => if i.val < j.val then Q.quad i j && (xor (x i) (u i) && xor (x j) (u j)) else false)))
            (xor (xorSum n (fun j => if i.val < j.val then Q.quad i j && (xor (x i) (v i) && xor (x j) (v j)) else false))
                 (xorSum n (fun j => if i.val < j.val then Q.quad i j && (x i && x j) else false)))) =
      xorSum n (fun i => xorSum n (fun j =>
        if i.val < j.val then Q.quad i j && xor (u i && v j) (v i && u j) else false)) := by
    apply xorSum_congr; intro i
    rw [← xorSum_xor, ← xorSum_xor, ← xorSum_xor]
    apply xorSum_congr; intro j
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      generalize Q.quad i j = qij
      generalize x i = xi; generalize x j = xj
      generalize u i = ui; generalize u j = uj
      generalize v i = vi; generalize v j = vj
      cases qij <;> cases xi <;> cases xj <;> cases ui <;> cases uj <;> cases vi <;> cases vj <;> rfl
    · simp [hlt]
  rw [hq]
  have hsplit :
      xorSum n (fun i => xorSum n (fun j =>
        if i.val < j.val then Q.quad i j && xor (u i && v j) (v i && u j) else false)) =
      xor (xorSum n (fun i => xorSum n (fun j => if i.val < j.val then Q.quad i j && (u i && v j) else false)))
          (xorSum n (fun i => xorSum n (fun j => if i.val < j.val then Q.quad i j && (v i && u j) else false))) := by
    rw [← xorSum_xor]
    apply xorSum_congr; intro i
    rw [← xorSum_xor]
    apply xorSum_congr; intro j
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]; exact bool_and_xor_left _ _ _
    · simp [hlt]
  rw [hsplit]
  have hswap :
      xorSum n (fun i => xorSum n (fun j => if i.val < j.val then Q.quad i j && (v i && u j) else false)) =
      xorSum n (fun i => xorSum n (fun j => if j.val < i.val then Q.quad j i && (u i && v j) else false)) := by
    rw [xorSum_swap]
    apply xorSum_congr; intro i
    apply xorSum_congr; intro j
    by_cases hlt : j.val < i.val
    · simp only [hlt, ↓reduceIte]; rw [bool_and_comm (v j) (u i)]
    · simp [hlt]
  rw [hswap, ← xorSum_xor]
  apply xorSum_congr; intro i
  rw [← xorSum_xor]
  apply xorSum_congr; intro j
  unfold altMat
  by_cases h1 : i.val < j.val
  · have h2 : ¬ (j.val < i.val) := by omega
    simp [h1, h2]
  · by_cases h2 : j.val < i.val
    · simp [h1, h2]
    · simp [h1, h2]

/-- Shifting inputs of a quadratic function by a constant vector `s` changes it by an affine function. -/
theorem isAffine_quad_shift {n : Nat} {f : BitString n → Bool} (hf : IsQuad f) (s : BitString n) :
    IsAffine (fun x => xor (f (xorVec x s)) (f x)) := by
  obtain ⟨Q, hQ⟩ := hf
  refine ⟨xor (evalQuad Q s) (evalQuad Q (zeroBit n)),
          fun i => xorSum n (fun j => altMat Q i j && s j), fun x => ?_⟩
  dsimp only
  rw [hQ (xorVec x s), hQ x]
  have hpol := quad_polarize Q (zeroBit n) x s
  have hz0 : xorVec (zeroBit n) (xorVec x s) = xorVec x s := by
    funext i; unfold xorVec zeroBit; exact bool_false_xor _
  have hz1 : xorVec (zeroBit n) x = x := by
    funext i; unfold xorVec zeroBit; exact bool_false_xor _
  have hz2 : xorVec (zeroBit n) s = s := by
    funext i; unfold xorVec zeroBit; exact bool_false_xor _
  rw [hz0, hz1, hz2] at hpol
  have hlin : xorSum n (fun i => xorSum n (fun j => altMat Q i j && s j) && x i) =
      xorSum n (fun i => xorSum n (fun j => altMat Q i j && (x i && s j))) := by
    apply xorSum_congr; intro i
    rw [← xorSum_and_right]
    apply xorSum_congr; intro j
    cases altMat Q i j <;> cases s j <;> cases x i <;> rfl
  rw [hlin, ← hpol]
  generalize evalQuad Q (xorVec x s) = A
  generalize evalQuad Q x = B
  generalize evalQuad Q s = C
  generalize evalQuad Q (zeroBit n) = D
  cases A <;> cases B <;> cases C <;> cases D <;> rfl

/-- Constant input shifts preserve multiplicative complexity of quadratic maps (via `mc_affine_shift`). -/
theorem mc_quad_shift_invariant {n m k : Nat} {F : Fin m → BitString n → Bool}
    (hQuad : ∀ r : Fin m, IsQuad (F r)) (s : BitString n)
    (hMC : HasMC (fun r x => F r (xorVec x s)) k) : HasMC F k := by
  have hA : ∀ r : Fin m, IsAffine (fun x => xor (F r (xorVec x s)) (F r x)) :=
    fun r => isAffine_quad_shift (hQuad r) s
  have hshift := mc_affine_shift hA hMC
  have heq : (fun r x => xor (F r (xorVec x s)) (xor (F r (xorVec x s)) (F r x))) = F := by
    funext r x; exact bool_xor_cancel_left _ _
  rw [heq] at hshift
  exact hshift

/-- Quadratic form of an alternating matrix evaluated on identical arguments vanishes identically. -/
theorem altMat_self_form_zero {n : Nat} {A : F2Matrix n n}
    (hdiag : ∀ i, A i i = false) (hsymm : ∀ i j, A i j = A j i) (v : BitString n) :
    xorSum n (fun i => xorSum n (fun j => A i j && (v i && v j))) = false := by
  have hsplit :
      xorSum n (fun i => xorSum n (fun j => A i j && (v i && v j))) =
      xor (xorSum n (fun i => xorSum n (fun j => if i = j then A i j && (v i && v j) else false)))
          (xor (xorSum n (fun i => xorSum n (fun j => if i.val < j.val then A i j && (v i && v j) else false)))
               (xorSum n (fun i => xorSum n (fun j => if j.val < i.val then A i j && (v i && v j) else false)))) := by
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
  have hd0 : xorSum n (fun i => xorSum n (fun j => if i = j then A i j && (v i && v j) else false)) = false := by
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
    intro i
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
    intro j
    by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · simp [hij]
  have hlower :
      xorSum n (fun i => xorSum n (fun j => if j.val < i.val then A i j && (v i && v j) else false)) =
      xorSum n (fun i => xorSum n (fun j => if i.val < j.val then A i j && (v i && v j) else false)) := by
    rw [xorSum_swap]
    apply xorSum_congr; intro i
    apply xorSum_congr; intro j
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      rw [hsymm j i, bool_and_comm (v j) (v i)]
    · simp [hlt]
  rw [hd0, hlower, bool_xor_self, bool_false_xor]

/-- Exact alternating matrix of any quadratic polynomial pulled back along any `AffineMap`. -/
theorem altMat_comp_affineMap {n' n : Nat} (T : AffineMap n' n) (Q : QuadPoly n) :
    ∃ Q' : QuadPoly n',
      (∀ y, evalQuad Q (evalAffine T y) = evalQuad Q' y) ∧
      altMat Q' = (fun a b => xorSum n (fun i => xorSum n (fun j => altMat Q i j && (T.M i a && T.M j b)))) := by
  obtain ⟨Q', hQ'⟩ := isQuad_comp_affineMap T ⟨Q, fun _ => rfl⟩
  refine ⟨Q', hQ', ?_⟩
  funext a b
  by_cases hab : a = b
  · subst hab
    rw [altMat_diag]
    exact (altMat_self_form_zero (altMat_diag Q) (altMat_symm Q) (fun i => T.M i a)).symm
  · have hT0 : evalAffine T (zeroBit n') = T.c := by
      funext i; unfold evalAffine zeroBit
      have hz : xorSum n' (fun j => T.M i j && false) = false :=
        Eq.trans (xorSum_congr (fun j => bool_and_false _)) (xorSum_zero n')
      rw [hz, bool_xor_false]
    have hTu : ∀ c : Fin n', evalAffine T (unitBit c) = xorVec T.c (fun i => T.M i c) := by
      intro c; funext i; unfold evalAffine unitBit xorVec
      congr 1
      have hc : xorSum n' (fun j => T.M i j && decide (j = c)) =
          xorSum n' (fun j => decide (j = c) && T.M i j) := by
        apply xorSum_congr; intro j; exact bool_and_comm _ _
      rw [hc, xorSum_decide_eq c (T.M i)]
    have hTp : evalAffine T (pairBit a b) = xorVec T.c (xorVec (fun i => T.M i a) (fun i => T.M i b)) := by
      funext i; unfold evalAffine pairBit xorVec
      congr 1
      have hc : xorSum n' (fun j => T.M i j && xor (decide (j = a)) (decide (j = b))) =
          xor (xorSum n' (fun j => decide (j = a) && T.M i j))
              (xorSum n' (fun j => decide (j = b) && T.M i j)) := by
        rw [← xorSum_xor]
        apply xorSum_congr; intro j
        rw [bool_and_xor_left, bool_and_comm (T.M i j), bool_and_comm (T.M i j)]
      rw [hc, xorSum_decide_eq a (T.M i), xorSum_decide_eq b (T.M i)]
    have hsd := evalQuad_secondDeriv Q' b a (zeroBit n')
    unfold deriv1 at hsd
    have hs11 : setCoord (setCoord (zeroBit n') b true) a true = pairBit a b := by
      funext t; unfold setCoord zeroBit pairBit
      by_cases hta : t = a
      · subst hta; simp [hab]
      · by_cases htb : t = b
        · subst htb; simp [hta]
        · simp [hta, htb]
    have hs10 : setCoord (setCoord (zeroBit n') b false) a true = unitBit a := by
      funext t; unfold setCoord zeroBit unitBit
      by_cases hta : t = a
      · subst hta; simp
      · by_cases htb : t = b <;> simp [hta, htb]
    have hs01 : setCoord (setCoord (zeroBit n') b true) a false = unitBit b := by
      funext t; unfold setCoord zeroBit unitBit
      by_cases hta : t = a
      · subst hta; simp [hab]
      · by_cases htb : t = b
        · subst htb; simp [Ne.symm hab]
        · simp [hta, htb]
    have hs00 : setCoord (setCoord (zeroBit n') b false) a false = zeroBit n' := by
      funext t; unfold setCoord zeroBit
      by_cases hta : t = a
      · subst hta; simp
      · by_cases htb : t = b <;> simp [hta, htb]
    rw [hs11, hs10, hs01, hs00, ← hQ', ← hQ', ← hQ', ← hQ'] at hsd
    dsimp only at hsd
    rw [hTp, hTu a, hTu b, hT0, bool_xor_four_swap] at hsd
    rw [← hsd, quad_polarize Q T.c (fun i => T.M i a) (fun i => T.M i b)]

/-- Most significant set bit index in `0..n` of a natural number `L`. -/
def msbNat : (n : Nat) → Nat → Nat
  | 0, _ => 0
  | k + 1, L => if bitAt L (k + 1) then k + 1 else msbNat k L

theorem msbNat_le : ∀ (n L : Nat), msbNat n L ≤ n
  | 0, _ => Nat.le_refl 0
  | k + 1, L => by
    unfold msbNat
    split
    · exact Nat.le_refl (k + 1)
    · exact Nat.le_trans (msbNat_le k L) (Nat.le_succ k)

theorem msbNat_lt (n L : Nat) : msbNat n L < n + 1 :=
  Nat.lt_succ_of_le (msbNat_le n L)

theorem bitAt_msbNat : ∀ (n L : Nat), 0 < L → L < 2 ^ (n + 1) → bitAt L (msbNat n L) = true
  | 0, L, hpos, hlt => by
    have hL : L = 1 := by simp at hlt; omega
    subst hL; rfl
  | k + 1, L, hpos, hlt => by
    unfold msbNat
    cases hb : bitAt L (k + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsmall : L < 2 ^ (k + 1) := by
        unfold bitAt at hb
        have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
        have hq_lt : L / 2 ^ (k + 1) < 2 := by
          apply Nat.div_lt_of_lt_mul
          rw [← hpow]; exact hlt
        have hq_mod : (L / 2 ^ (k + 1)) % 2 ≠ 1 := by
          intro heq
          have : ((L / 2 ^ (k + 1)) % 2 == 1) = true := by simp [heq]
          rw [this] at hb; cases hb
        have hq0 : L / 2 ^ (k + 1) = 0 := by
          generalize hq : L / 2 ^ (k + 1) = q at hq_lt hq_mod
          omega
        have hdm := Nat.div_add_mod L (2 ^ (k + 1))
        have hpos2 : 0 < 2 ^ (k + 1) := by have := @Nat.one_le_two_pow (k + 1); omega
        have hmod := Nat.mod_lt L hpos2
        rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
        omega
      exact bitAt_msbNat k L hpos hsmall
    · simp only [↓reduceIte]; exact hb

theorem skipIdx_ne {k : Nat} (p : Fin (k + 1)) (q : Fin k) : skipIdx p q ≠ p := by
  intro heq
  have hv := congrArg Fin.val heq
  unfold skipIdx at hv
  split at hv <;> dsimp only at hv <;> omega

theorem skipIdx_injective {k : Nat} (p : Fin (k + 1)) {q1 q2 : Fin k}
    (h : skipIdx p q1 = skipIdx p q2) : q1 = q2 := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  unfold skipIdx at hv
  split at hv <;> split at hv <;> dsimp only at hv <;> omega

theorem xorSum_split_skipIdx {k : Nat} (p : Fin (k + 1)) (f : Fin (k + 1) → Bool) :
    xorSum (k + 1) f = xor (f p) (xorSum k (fun q => f (skipIdx p q))) := by
  rw [xorSum_split_at p f, xorSum_skip_false p _ (by simp)]
  congr 1
  apply xorSum_congr; intro q
  simp [skipIdx_ne p q]

/-- Standard hyperplane parameterization embedding `BitString n` onto `{x : BitString (n+1) | L · x = b}`
    by eliminating coordinate `p = msbNat n L`. -/
def hyperplaneMap (n : Nat) (L : Nat) (b : Bool) : AffineMap n (n + 1) where
  c := fun i => if i.val = msbNat n L then b else false
  M := fun i q =>
    let p : Fin (n + 1) := ⟨msbNat n L, msbNat_lt n L⟩
    if i = p then bitAt L (skipIdx p q).val else decide (i = skipIdx p q)

theorem evalAffine_hyperplaneMap_skip {n L : Nat} {b : Bool} (y : BitString n) (q : Fin n) :
    let p : Fin (n + 1) := ⟨msbNat n L, msbNat_lt n L⟩
    evalAffine (hyperplaneMap n L b) y (skipIdx p q) = y q := by
  intro p
  unfold evalAffine hyperplaneMap
  dsimp only
  have hne : skipIdx p q ≠ p := skipIdx_ne p q
  have hvne : (skipIdx p q).val ≠ msbNat n L := fun e => hne (Fin.ext e)
  simp only [hvne, ↓reduceIte, bool_false_xor]
  have hc : xorSum n (fun j =>
      (if skipIdx p q = ⟨msbNat n L, msbNat_lt n L⟩
       then bitAt L (skipIdx ⟨msbNat n L, msbNat_lt n L⟩ j).val
       else decide (skipIdx p q = skipIdx ⟨msbNat n L, msbNat_lt n L⟩ j)) && y j) =
      xorSum n (fun j => decide (j = q) && y j) := by
    apply xorSum_congr; intro j
    have hne' : skipIdx p q ≠ ⟨msbNat n L, msbNat_lt n L⟩ := hne
    simp only [hne', ↓reduceIte]
    by_cases hj : j = q
    · subst hj; simp [p]
    · have hne2 : skipIdx p q ≠ skipIdx p j := fun e => hj (skipIdx_injective p e).symm
      simp [hj, hne2, p]
  rw [hc, xorSum_decide_eq q y]

theorem evalAffine_hyperplaneMap_msb {n L : Nat} {b : Bool} (y : BitString n) :
    let p : Fin (n + 1) := ⟨msbNat n L, msbNat_lt n L⟩
    evalAffine (hyperplaneMap n L b) y p =
    xor b (xorSum n (fun q => bitAt L (skipIdx p q).val && y q)) := by
  intro p
  unfold evalAffine hyperplaneMap
  simp [p]

theorem hyperplaneMap_dot_eq {n L : Nat} (hpos : 0 < L) (hlt : L < 2 ^ (n + 1)) (b : Bool)
    (y : BitString n) :
    xorSum (n + 1) (fun i => bitAt L i.val && evalAffine (hyperplaneMap n L b) y i) = b := by
  let p : Fin (n + 1) := ⟨msbNat n L, msbNat_lt n L⟩
  rw [xorSum_split_skipIdx p]
  have hp : bitAt L p.val = true := bitAt_msbNat n L hpos hlt
  rw [hp, bool_true_and, evalAffine_hyperplaneMap_msb]
  have hrest : xorSum n (fun q => bitAt L (skipIdx p q).val &&
      evalAffine (hyperplaneMap n L b) y (skipIdx p q)) =
      xorSum n (fun q => bitAt L (skipIdx p q).val && y q) := by
    apply xorSum_congr; intro q
    rw [evalAffine_hyperplaneMap_skip]
  rw [hrest, bool_xor_cancel_right]

/-- Constant-shift invariance across affine hyperplanes `L · x = true` vs `L · x = false`
    for any quadratic map `F`. -/
theorem mc_quad_hyperplane_shift_invariant {n m k L : Nat}
    {F : Fin m → BitString (n + 1) → Bool}
    (hQuad : ∀ r : Fin m, IsQuad (F r))
    (b : Bool)
    (hMC : HasMC (fun r y => F r (evalAffine (hyperplaneMap n L b) y)) k) :
    HasMC (fun r y => F r (evalAffine (hyperplaneMap n L false) y)) k := by
  cases b
  · exact hMC
  · let p : Fin (n + 1) := ⟨msbNat n L, msbNat_lt n L⟩
    have hshift : ∀ y : BitString n,
        evalAffine (hyperplaneMap n L true) y =
        xorVec (evalAffine (hyperplaneMap n L false) y) (unitBit p) := by
      intro y; funext i
      unfold evalAffine hyperplaneMap xorVec unitBit
      dsimp only
      by_cases hi : i = p
      · subst hi
        simp only [↓reduceIte, decide_true, p]
        generalize xorSum n (fun j => bitAt L (skipIdx ⟨msbNat n L, msbNat_lt n L⟩ j).val && y j) = S
        cases S <;> rfl
      · have hne : i.val ≠ msbNat n L := fun e => hi (Fin.ext e)
        simp [hi, hne]
    have hA : ∀ r : Fin m, IsAffine (fun y =>
        xor (F r (evalAffine (hyperplaneMap n L true) y))
            (F r (evalAffine (hyperplaneMap n L false) y))) := by
      intro r
      have hsh := isAffine_quad_shift (hQuad r) (unitBit p)
      have hcomp := isAffine_comp_affineMap (hyperplaneMap n L false) hsh
      obtain ⟨c, a, hca⟩ := hcomp
      refine ⟨c, a, fun y => ?_⟩
      dsimp only
      rw [hshift y]
      exact hca y
    have hres := mc_affine_shift hA hMC
    have heq : (fun r y => xor (F r (evalAffine (hyperplaneMap n L true) y))
        (xor (F r (evalAffine (hyperplaneMap n L true) y))
             (F r (evalAffine (hyperplaneMap n L false) y)))) =
        (fun r y => F r (evalAffine (hyperplaneMap n L false) y)) := by
      funext r y; exact bool_xor_cancel_left _ _
    rw [heq] at hres
    exact hres

/-- Closed-form alternating matrix restriction under `hyperplaneMap n L b`. -/
def restrictAltMat (n : Nat) (A : F2Matrix (n + 1) (n + 1)) (L : Nat) : F2Matrix n n :=
  fun a b =>
    let p : Fin (n + 1) := ⟨msbNat n L, msbNat_lt n L⟩
    let oi := skipIdx p a
    let oj := skipIdx p b
    xor (A oi oj) (xor (bitAt L oi.val && A p oj) (bitAt L oj.val && A p oi))

theorem altMat_hyperplaneMap {n L : Nat} (b : Bool) (Q : QuadPoly (n + 1)) :
    ∃ Q' : QuadPoly n,
      (∀ y, evalQuad Q (evalAffine (hyperplaneMap n L b) y) = evalQuad Q' y) ∧
      altMat Q' = restrictAltMat n (altMat Q) L := by
  obtain ⟨Q', hQ', hAlt⟩ := altMat_comp_affineMap (hyperplaneMap n L b) Q
  refine ⟨Q', hQ', ?_⟩
  rw [hAlt]
  funext a c
  let p : Fin (n + 1) := ⟨msbNat n L, msbNat_lt n L⟩
  have hcol : ∀ (g : Fin (n + 1) → Bool) (u : Fin n),
      xorSum (n + 1) (fun i => g i && (hyperplaneMap n L b).M i u) =
      xor (g p && bitAt L (skipIdx p u).val) (g (skipIdx p u)) := by
    intro g u
    rw [xorSum_split_skipIdx p]
    congr 1
    · unfold hyperplaneMap; simp [p]
    · have hc : xorSum n (fun q => g (skipIdx p q) && (hyperplaneMap n L b).M (skipIdx p q) u) =
          xorSum n (fun q => decide (q = u) && g (skipIdx p q)) := by
        apply xorSum_congr; intro q
        unfold hyperplaneMap
        dsimp only
        have hne : skipIdx p q ≠ ⟨msbNat n L, msbNat_lt n L⟩ := skipIdx_ne p q
        simp only [hne, ↓reduceIte]
        by_cases hqu : q = u
        · subst hqu; simp [p]
        · have hne2 : skipIdx p q ≠ skipIdx p u := fun e => hqu (skipIdx_injective p e)
          simp [hqu, hne2, p]
      rw [hc, xorSum_decide_eq u (fun q => g (skipIdx p q))]
  have hinner : ∀ i : Fin (n + 1),
      xorSum (n + 1) (fun j => altMat Q i j && ((hyperplaneMap n L b).M i a && (hyperplaneMap n L b).M j c)) =
      (xor (altMat Q i p && bitAt L (skipIdx p c).val) (altMat Q i (skipIdx p c)) &&
       (hyperplaneMap n L b).M i a) := by
    intro i
    have h1 : xorSum (n + 1) (fun j => altMat Q i j && ((hyperplaneMap n L b).M i a && (hyperplaneMap n L b).M j c)) =
        xorSum (n + 1) (fun j => (altMat Q i j && (hyperplaneMap n L b).M j c) && (hyperplaneMap n L b).M i a) := by
      apply xorSum_congr; intro j
      cases altMat Q i j <;> cases (hyperplaneMap n L b).M i a <;> cases (hyperplaneMap n L b).M j c <;> rfl
    rw [h1, xorSum_and_right, hcol (fun j => altMat Q i j) c]
  have houter := xorSum_congr hinner
  rw [houter, hcol _ a]
  unfold restrictAltMat
  dsimp only [p]
  rw [altMat_diag Q p, altMat_symm Q (skipIdx p a) p]
  generalize altMat Q (skipIdx p a) (skipIdx p c) = X
  generalize altMat Q p (skipIdx p c) = Y
  generalize altMat Q p (skipIdx p a) = Z
  generalize bitAt L (skipIdx p a).val = ma
  generalize bitAt L (skipIdx p c).val = mc
  cases X <;> cases Y <;> cases Z <;> cases ma <;> cases mc <;> rfl

/-- Universal `F_2` linearity lemma: any additive map fixing `0` equals `mulVec` of its basis matrix. -/
theorem f2_linear_eq_mulVec {n m : Nat} (f : BitString n → BitString m)
    (h0 : f (zeroBit n) = zeroBit m)
    (hxor : ∀ x y, f (xorVec x y) = xorVec (f x) (f y))
    (x : BitString n) (i : Fin m) :
    f x i = mulVec (fun r c => f (unitBit c) r) x i := by
  let pref : (k : Nat) → k ≤ n → BitString n := fun k _ t =>
    if t.val < k then x t else false
  have hpref : ∀ (k : Nat) (hk : k ≤ n),
      f (pref k hk) i = xorSum k (fun c => f (unitBit ⟨c.val, Nat.lt_of_lt_of_le c.isLt hk⟩) i &&
        x ⟨c.val, Nat.lt_of_lt_of_le c.isLt hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hz : pref 0 (Nat.zero_le n) = zeroBit n := by
        funext t; unfold pref zeroBit; simp
      rw [hz, h0]; rfl
    | succ k ih =>
      intro hk
      let idx : Fin n := ⟨k, hk⟩
      have hdecomp : pref (k + 1) hk =
          xorVec (pref k (Nat.le_of_succ_le hk)) (if x idx then unitBit idx else zeroBit n) := by
        funext t; unfold pref xorVec unitBit zeroBit
        by_cases htk : t.val < k
        · have hne : t ≠ idx := fun e => by have := congrArg Fin.val e; dsimp [idx] at this; omega
          have htk1 : t.val < k + 1 := Nat.lt_succ_of_lt htk
          cases x idx <;> simp [htk, htk1, hne]
        · by_cases hteq : t.val = k
          · have heq : t = idx := Fin.ext hteq
            subst heq
            have hlt1 : k < k + 1 := Nat.lt_succ_self k
            cases hx : x ⟨k, hk⟩ <;> simp [htk, hlt1, idx]
          · have hnot1 : ¬ (t.val < k + 1) := by omega
            have hne : t ≠ idx := fun e => hteq (congrArg Fin.val e)
            cases x idx <;> simp [htk, hnot1, hne]
      rw [hdecomp, hxor]
      dsimp only [xorVec]
      rw [ih (Nat.le_of_succ_le hk)]
      simp only [xorSum]
      congr 1
      cases hx : x idx
      · simp [h0, zeroBit]
      · simp [idx]
  have hfull : pref n (Nat.le_refl n) = x := by
    funext t; unfold pref; simp [t.isLt]
  have hres := hpref n (Nat.le_refl n)
  rw [hfull] at hres
  exact hres

/-! ## Section 2: Materialized Alternating Matrices & Kernel-Fast Reflection Verifiers -/

def ix3Val : Ix3 → Nat | .i0 => 0 | .i1 => 1 | .i2 => 2
def ix4Val : Ix4 → Nat | .i0 => 0 | .i1 => 1 | .i2 => 2 | .i3 => 3
def ix5Val : Ix5 → Nat | .i0 => 0 | .i1 => 1 | .i2 => 2 | .i3 => 3 | .i4 => 4
def ix6Val : Ix6 → Nat | .i0 => 0 | .i1 => 1 | .i2 => 2 | .i3 => 3 | .i4 => 4 | .i5 => 5
def ix7Val : Ix7 → Nat | .i0 => 0 | .i1 => 1 | .i2 => 2 | .i3 => 3 | .i4 => 4 | .i5 => 5 | .i6 => 6
def ix8Val : Ix8 → Nat | .i0 => 0 | .i1 => 1 | .i2 => 2 | .i3 => 3 | .i4 => 4 | .i5 => 5 | .i6 => 6 | .i7 => 7

def toIx3 (i : Fin 3) : Ix3 := match i.val with | 0 => .i0 | 1 => .i1 | _ => .i2
def toIx4 (i : Fin 4) : Ix4 := match i.val with | 0 => .i0 | 1 => .i1 | 2 => .i2 | _ => .i3
def toIx5 (i : Fin 5) : Ix5 := match i.val with | 0 => .i0 | 1 => .i1 | 2 => .i2 | 3 => .i3 | _ => .i4
def toIx6 (i : Fin 6) : Ix6 := match i.val with | 0 => .i0 | 1 => .i1 | 2 => .i2 | 3 => .i3 | 4 => .i4 | _ => .i5
def toIx7 (i : Fin 7) : Ix7 := match i.val with | 0 => .i0 | 1 => .i1 | 2 => .i2 | 3 => .i3 | 4 => .i4 | 5 => .i5 | _ => .i6
def toIx8 (i : Fin 8) : Ix8 := match i.val with | 0 => .i0 | 1 => .i1 | 2 => .i2 | 3 => .i3 | 4 => .i4 | 5 => .i5 | 6 => .i6 | _ => .i7

def fromIx3 : Ix3 → Fin 3 | .i0 => ⟨0, by omega⟩ | .i1 => ⟨1, by omega⟩ | .i2 => ⟨2, by omega⟩
def fromIx4 : Ix4 → Fin 4 | .i0 => ⟨0, by omega⟩ | .i1 => ⟨1, by omega⟩ | .i2 => ⟨2, by omega⟩ | .i3 => ⟨3, by omega⟩
def fromIx5 : Ix5 → Fin 5 | .i0 => ⟨0, by omega⟩ | .i1 => ⟨1, by omega⟩ | .i2 => ⟨2, by omega⟩ | .i3 => ⟨3, by omega⟩ | .i4 => ⟨4, by omega⟩
def fromIx6 : Ix6 → Fin 6 | .i0 => ⟨0, by omega⟩ | .i1 => ⟨1, by omega⟩ | .i2 => ⟨2, by omega⟩ | .i3 => ⟨3, by omega⟩ | .i4 => ⟨4, by omega⟩ | .i5 => ⟨5, by omega⟩
def fromIx7 : Ix7 → Fin 7 | .i0 => ⟨0, by omega⟩ | .i1 => ⟨1, by omega⟩ | .i2 => ⟨2, by omega⟩ | .i3 => ⟨3, by omega⟩ | .i4 => ⟨4, by omega⟩ | .i5 => ⟨5, by omega⟩ | .i6 => ⟨6, by omega⟩
def fromIx8 : Ix8 → Fin 8 | .i0 => ⟨0, by omega⟩ | .i1 => ⟨1, by omega⟩ | .i2 => ⟨2, by omega⟩ | .i3 => ⟨3, by omega⟩ | .i4 => ⟨4, by omega⟩ | .i5 => ⟨5, by omega⟩ | .i6 => ⟨6, by omega⟩ | .i7 => ⟨7, by omega⟩

theorem toIx5_fromIx5 (x : Ix5) : toIx5 (fromIx5 x) = x := by cases x <;> rfl
theorem toIx6_fromIx6 (x : Ix6) : toIx6 (fromIx6 x) = x := by cases x <;> rfl
theorem toIx7_fromIx7 (x : Ix7) : toIx7 (fromIx7 x) = x := by cases x <;> rfl

/-- Flat 21-bit alternating `7 × 7` matrix over `F_2`. -/
structure Alt7 where
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e04 : Bool
  e05 : Bool
  e06 : Bool
  e12 : Bool
  e13 : Bool
  e14 : Bool
  e15 : Bool
  e16 : Bool
  e23 : Bool
  e24 : Bool
  e25 : Bool
  e26 : Bool
  e34 : Bool
  e35 : Bool
  e36 : Bool
  e45 : Bool
  e46 : Bool
  e56 : Bool

/-- Flat 15-bit alternating `6 × 6` matrix over `F_2`. -/
structure Alt6 where
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e04 : Bool
  e05 : Bool
  e12 : Bool
  e13 : Bool
  e14 : Bool
  e15 : Bool
  e23 : Bool
  e24 : Bool
  e25 : Bool
  e34 : Bool
  e35 : Bool
  e45 : Bool

/-- Flat 10-bit alternating `5 × 5` matrix over `F_2`. -/
structure Alt5 where
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e04 : Bool
  e12 : Bool
  e13 : Bool
  e14 : Bool
  e23 : Bool
  e24 : Bool
  e34 : Bool

def get7 (q : Alt7) : Ix7 → Ix7 → Bool
  | .i0, .i1 => q.e01 | .i0, .i2 => q.e02 | .i0, .i3 => q.e03 | .i0, .i4 => q.e04 | .i0, .i5 => q.e05 | .i0, .i6 => q.e06
  | .i1, .i0 => q.e01 | .i1, .i2 => q.e12 | .i1, .i3 => q.e13 | .i1, .i4 => q.e14 | .i1, .i5 => q.e15 | .i1, .i6 => q.e16
  | .i2, .i0 => q.e02 | .i2, .i1 => q.e12 | .i2, .i3 => q.e23 | .i2, .i4 => q.e24 | .i2, .i5 => q.e25 | .i2, .i6 => q.e26
  | .i3, .i0 => q.e03 | .i3, .i1 => q.e13 | .i3, .i2 => q.e23 | .i3, .i4 => q.e34 | .i3, .i5 => q.e35 | .i3, .i6 => q.e36
  | .i4, .i0 => q.e04 | .i4, .i1 => q.e14 | .i4, .i2 => q.e24 | .i4, .i3 => q.e34 | .i4, .i5 => q.e45 | .i4, .i6 => q.e46
  | .i5, .i0 => q.e05 | .i5, .i1 => q.e15 | .i5, .i2 => q.e25 | .i5, .i3 => q.e35 | .i5, .i4 => q.e45 | .i5, .i6 => q.e56
  | .i6, .i0 => q.e06 | .i6, .i1 => q.e16 | .i6, .i2 => q.e26 | .i6, .i3 => q.e36 | .i6, .i4 => q.e46 | .i6, .i5 => q.e56
  | _, _ => false

def get6 (q : Alt6) : Ix6 → Ix6 → Bool
  | .i0, .i1 => q.e01 | .i0, .i2 => q.e02 | .i0, .i3 => q.e03 | .i0, .i4 => q.e04 | .i0, .i5 => q.e05
  | .i1, .i0 => q.e01 | .i1, .i2 => q.e12 | .i1, .i3 => q.e13 | .i1, .i4 => q.e14 | .i1, .i5 => q.e15
  | .i2, .i0 => q.e02 | .i2, .i1 => q.e12 | .i2, .i3 => q.e23 | .i2, .i4 => q.e24 | .i2, .i5 => q.e25
  | .i3, .i0 => q.e03 | .i3, .i1 => q.e13 | .i3, .i2 => q.e23 | .i3, .i4 => q.e34 | .i3, .i5 => q.e35
  | .i4, .i0 => q.e04 | .i4, .i1 => q.e14 | .i4, .i2 => q.e24 | .i4, .i3 => q.e34 | .i4, .i5 => q.e45
  | .i5, .i0 => q.e05 | .i5, .i1 => q.e15 | .i5, .i2 => q.e25 | .i5, .i3 => q.e35 | .i5, .i4 => q.e45
  | _, _ => false

def get5 (q : Alt5) : Ix5 → Ix5 → Bool
  | .i0, .i1 => q.e01 | .i0, .i2 => q.e02 | .i0, .i3 => q.e03 | .i0, .i4 => q.e04
  | .i1, .i0 => q.e01 | .i1, .i2 => q.e12 | .i1, .i3 => q.e13 | .i1, .i4 => q.e14
  | .i2, .i0 => q.e02 | .i2, .i1 => q.e12 | .i2, .i3 => q.e23 | .i2, .i4 => q.e24
  | .i3, .i0 => q.e03 | .i3, .i1 => q.e13 | .i3, .i2 => q.e23 | .i3, .i4 => q.e34
  | .i4, .i0 => q.e04 | .i4, .i1 => q.e14 | .i4, .i2 => q.e24 | .i4, .i3 => q.e34
  | _, _ => false

theorem get7_diag (q : Alt7) (a : Ix7) : get7 q a a = false := by cases a <;> rfl
theorem get7_symm (q : Alt7) (a b : Ix7) : get7 q a b = get7 q b a := by cases a <;> cases b <;> rfl
theorem get6_diag (q : Alt6) (a : Ix6) : get6 q a a = false := by cases a <;> rfl
theorem get6_symm (q : Alt6) (a b : Ix6) : get6 q a b = get6 q b a := by cases a <;> cases b <;> rfl
theorem get5_diag (q : Alt5) (a : Ix5) : get5 q a a = false := by cases a <;> rfl
theorem get5_symm (q : Alt5) (a b : Ix5) : get5 q a b = get5 q b a := by cases a <;> cases b <;> rfl

def alt7ToMat (q : Alt7) : F2Matrix 7 7 := fun i j => get7 q (toIx7 i) (toIx7 j)
def alt6ToMat (q : Alt6) : F2Matrix 6 6 := fun i j => get6 q (toIx6 i) (toIx6 j)
def alt5ToMat (q : Alt5) : F2Matrix 5 5 := fun i j => get5 q (toIx5 i) (toIx5 j)

def skipIx7 : Ix7 → Ix6 → Ix7
  | .i0, .i0 => .i1 | .i0, .i1 => .i2 | .i0, .i2 => .i3 | .i0, .i3 => .i4 | .i0, .i4 => .i5 | .i0, .i5 => .i6
  | .i1, .i0 => .i0 | .i1, .i1 => .i2 | .i1, .i2 => .i3 | .i1, .i3 => .i4 | .i1, .i4 => .i5 | .i1, .i5 => .i6
  | .i2, .i0 => .i0 | .i2, .i1 => .i1 | .i2, .i2 => .i3 | .i2, .i3 => .i4 | .i2, .i4 => .i5 | .i2, .i5 => .i6
  | .i3, .i0 => .i0 | .i3, .i1 => .i1 | .i3, .i2 => .i2 | .i3, .i3 => .i4 | .i3, .i4 => .i5 | .i3, .i5 => .i6
  | .i4, .i0 => .i0 | .i4, .i1 => .i1 | .i4, .i2 => .i2 | .i4, .i3 => .i3 | .i4, .i4 => .i5 | .i4, .i5 => .i6
  | .i5, .i0 => .i0 | .i5, .i1 => .i1 | .i5, .i2 => .i2 | .i5, .i3 => .i3 | .i5, .i4 => .i4 | .i5, .i5 => .i6
  | .i6, .i0 => .i0 | .i6, .i1 => .i1 | .i6, .i2 => .i2 | .i6, .i3 => .i3 | .i6, .i4 => .i4 | .i6, .i5 => .i5

def skipIx6 : Ix6 → Ix5 → Ix6
  | .i0, .i0 => .i1 | .i0, .i1 => .i2 | .i0, .i2 => .i3 | .i0, .i3 => .i4 | .i0, .i4 => .i5
  | .i1, .i0 => .i0 | .i1, .i1 => .i2 | .i1, .i2 => .i3 | .i1, .i3 => .i4 | .i1, .i4 => .i5
  | .i2, .i0 => .i0 | .i2, .i1 => .i1 | .i2, .i2 => .i3 | .i2, .i3 => .i4 | .i2, .i4 => .i5
  | .i3, .i0 => .i0 | .i3, .i1 => .i1 | .i3, .i2 => .i2 | .i3, .i3 => .i4 | .i3, .i4 => .i5
  | .i4, .i0 => .i0 | .i4, .i1 => .i1 | .i4, .i2 => .i2 | .i4, .i3 => .i3 | .i4, .i4 => .i5
  | .i5, .i0 => .i0 | .i5, .i1 => .i1 | .i5, .i2 => .i2 | .i5, .i3 => .i3 | .i5, .i4 => .i4

theorem skipIx7_eq (p : Fin 7) (a : Fin 6) : skipIx7 (toIx7 p) (toIx6 a) = toIx7 (skipIdx p a) := by
  revert p a; decide

theorem skipIx6_eq (p : Fin 6) (a : Fin 5) : skipIx6 (toIx6 p) (toIx5 a) = toIx6 (skipIdx p a) := by
  revert p a; decide

def msb7Bools (_b0 b1 b2 b3 b4 b5 b6 : Bool) : Ix7 :=
  if b6 then .i6 else if b5 then .i5 else if b4 then .i4
  else if b3 then .i3 else if b2 then .i2 else if b1 then .i1 else .i0

def msb6Bools (_b0 b1 b2 b3 b4 b5 : Bool) : Ix6 :=
  if b5 then .i5 else if b4 then .i4 else if b3 then .i3
  else if b2 then .i2 else if b1 then .i1 else .i0

def getBit7 (b0 b1 b2 b3 b4 b5 b6 : Bool) : Ix7 → Bool
  | .i0 => b0 | .i1 => b1 | .i2 => b2 | .i3 => b3 | .i4 => b4 | .i5 => b5 | .i6 => b6

def getBit6 (b0 b1 b2 b3 b4 b5 : Bool) : Ix6 → Bool
  | .i0 => b0 | .i1 => b1 | .i2 => b2 | .i3 => b3 | .i4 => b4 | .i5 => b5

/-- Fast GMP-div-based restriction of a materialized `Alt7` to hyperplane `L2`. -/
def restrict7to6Alt (q : Alt7) (L2 : Nat) : Alt6 :=
  let b0 := L2 % 2 == 1; let l1 := L2 / 2
  let b1 := l1 % 2 == 1; let l2 := l1 / 2
  let b2 := l2 % 2 == 1; let l3 := l2 / 2
  let b3 := l3 % 2 == 1; let l4 := l3 / 2
  let b4 := l4 % 2 == 1; let l5 := l4 / 2
  let b5 := l5 % 2 == 1; let b6 := (l5 / 2) % 2 == 1
  let p := msb7Bools b0 b1 b2 b3 b4 b5 b6
  let gm := getBit7 b0 b1 b2 b3 b4 b5 b6
  let o0 := skipIx7 p .i0; let o1 := skipIx7 p .i1; let o2 := skipIx7 p .i2
  let o3 := skipIx7 p .i3; let o4 := skipIx7 p .i4; let o5 := skipIx7 p .i5
  let m0 := gm o0; let m1 := gm o1; let m2 := gm o2
  let m3 := gm o3; let m4 := gm o4; let m5 := gm o5
  let ap0 := get7 q p o0; let ap1 := get7 q p o1; let ap2 := get7 q p o2
  let ap3 := get7 q p o3; let ap4 := get7 q p o4; let ap5 := get7 q p o5
  { e01 := xor (get7 q o0 o1) (xor (m0 && ap1) (m1 && ap0))
    e02 := xor (get7 q o0 o2) (xor (m0 && ap2) (m2 && ap0))
    e03 := xor (get7 q o0 o3) (xor (m0 && ap3) (m3 && ap0))
    e04 := xor (get7 q o0 o4) (xor (m0 && ap4) (m4 && ap0))
    e05 := xor (get7 q o0 o5) (xor (m0 && ap5) (m5 && ap0))
    e12 := xor (get7 q o1 o2) (xor (m1 && ap2) (m2 && ap1))
    e13 := xor (get7 q o1 o3) (xor (m1 && ap3) (m3 && ap1))
    e14 := xor (get7 q o1 o4) (xor (m1 && ap4) (m4 && ap1))
    e15 := xor (get7 q o1 o5) (xor (m1 && ap5) (m5 && ap1))
    e23 := xor (get7 q o2 o3) (xor (m2 && ap3) (m3 && ap2))
    e24 := xor (get7 q o2 o4) (xor (m2 && ap4) (m4 && ap2))
    e25 := xor (get7 q o2 o5) (xor (m2 && ap5) (m5 && ap2))
    e34 := xor (get7 q o3 o4) (xor (m3 && ap4) (m4 && ap3))
    e35 := xor (get7 q o3 o5) (xor (m3 && ap5) (m5 && ap3))
    e45 := xor (get7 q o4 o5) (xor (m4 && ap5) (m5 && ap4)) }

/-- Fast GMP-div-based restriction of a materialized `Alt6` to hyperplane `L3`. -/
def restrict6to5Alt (q : Alt6) (L3 : Nat) : Alt5 :=
  let b0 := L3 % 2 == 1; let l1 := L3 / 2
  let b1 := l1 % 2 == 1; let l2 := l1 / 2
  let b2 := l2 % 2 == 1; let l3 := l2 / 2
  let b3 := l3 % 2 == 1; let l4 := l3 / 2
  let b4 := l4 % 2 == 1; let b5 := (l4 / 2) % 2 == 1
  let p := msb6Bools b0 b1 b2 b3 b4 b5
  let gm := getBit6 b0 b1 b2 b3 b4 b5
  let o0 := skipIx6 p .i0; let o1 := skipIx6 p .i1; let o2 := skipIx6 p .i2
  let o3 := skipIx6 p .i3; let o4 := skipIx6 p .i4
  let m0 := gm o0; let m1 := gm o1; let m2 := gm o2; let m3 := gm o3; let m4 := gm o4
  let ap0 := get6 q p o0; let ap1 := get6 q p o1; let ap2 := get6 q p o2
  let ap3 := get6 q p o3; let ap4 := get6 q p o4
  { e01 := xor (get6 q o0 o1) (xor (m0 && ap1) (m1 && ap0))
    e02 := xor (get6 q o0 o2) (xor (m0 && ap2) (m2 && ap0))
    e03 := xor (get6 q o0 o3) (xor (m0 && ap3) (m3 && ap0))
    e04 := xor (get6 q o0 o4) (xor (m0 && ap4) (m4 && ap0))
    e12 := xor (get6 q o1 o2) (xor (m1 && ap2) (m2 && ap1))
    e13 := xor (get6 q o1 o3) (xor (m1 && ap3) (m3 && ap1))
    e14 := xor (get6 q o1 o4) (xor (m1 && ap4) (m4 && ap1))
    e23 := xor (get6 q o2 o3) (xor (m2 && ap3) (m3 && ap2))
    e24 := xor (get6 q o2 o4) (xor (m2 && ap4) (m4 && ap2))
    e34 := xor (get6 q o3 o4) (xor (m3 && ap4) (m4 && ap3)) }

theorem msb7Bools_eq (L : Fin 128) :
    let b0 := L.val % 2 == 1; let l1 := L.val / 2
    let b1 := l1 % 2 == 1; let l2 := l1 / 2
    let b2 := l2 % 2 == 1; let l3 := l2 / 2
    let b3 := l3 % 2 == 1; let l4 := l3 / 2
    let b4 := l4 % 2 == 1; let l5 := l4 / 2
    let b5 := l5 % 2 == 1; let b6 := (l5 / 2) % 2 == 1
    msb7Bools b0 b1 b2 b3 b4 b5 b6 = toIx7 ⟨msbNat 6 L.val, msbNat_lt 6 L.val⟩ := by
  revert L; decide

theorem getBit7_eq (L : Fin 128) (i : Fin 7) :
    let b0 := L.val % 2 == 1; let l1 := L.val / 2
    let b1 := l1 % 2 == 1; let l2 := l1 / 2
    let b2 := l2 % 2 == 1; let l3 := l2 / 2
    let b3 := l3 % 2 == 1; let l4 := l3 / 2
    let b4 := l4 % 2 == 1; let l5 := l4 / 2
    let b5 := l5 % 2 == 1; let b6 := (l5 / 2) % 2 == 1
    getBit7 b0 b1 b2 b3 b4 b5 b6 (toIx7 i) = bitAt L.val i.val := by
  revert L i; decide

theorem msb6Bools_eq (L : Fin 64) :
    let b0 := L.val % 2 == 1; let l1 := L.val / 2
    let b1 := l1 % 2 == 1; let l2 := l1 / 2
    let b2 := l2 % 2 == 1; let l3 := l2 / 2
    let b3 := l3 % 2 == 1; let l4 := l3 / 2
    let b4 := l4 % 2 == 1; let b5 := (l4 / 2) % 2 == 1
    msb6Bools b0 b1 b2 b3 b4 b5 = toIx6 ⟨msbNat 5 L.val, msbNat_lt 5 L.val⟩ := by
  revert L; decide

theorem getBit6_eq (L : Fin 64) (i : Fin 6) :
    let b0 := L.val % 2 == 1; let l1 := L.val / 2
    let b1 := l1 % 2 == 1; let l2 := l1 / 2
    let b2 := l2 % 2 == 1; let l3 := l2 / 2
    let b3 := l3 % 2 == 1; let l4 := l3 / 2
    let b4 := l4 % 2 == 1; let b5 := (l4 / 2) % 2 == 1
    getBit6 b0 b1 b2 b3 b4 b5 (toIx6 i) = bitAt L.val i.val := by
  revert L i; decide

theorem get6_restrict7to6Alt_gen (q : Alt7) (L : Nat) (a b : Ix6) :
    let b0 := L % 2 == 1; let l1 := L / 2
    let b1 := l1 % 2 == 1; let l2 := l1 / 2
    let b2 := l2 % 2 == 1; let l3 := l2 / 2
    let b3 := l3 % 2 == 1; let l4 := l3 / 2
    let b4 := l4 % 2 == 1; let l5 := l4 / 2
    let b5 := l5 % 2 == 1; let b6 := (l5 / 2) % 2 == 1
    let p := msb7Bools b0 b1 b2 b3 b4 b5 b6
    let gm := getBit7 b0 b1 b2 b3 b4 b5 b6
    get6 (restrict7to6Alt q L) a b =
    xor (get7 q (skipIx7 p a) (skipIx7 p b))
        (xor (gm (skipIx7 p a) && get7 q p (skipIx7 p b))
             (gm (skipIx7 p b) && get7 q p (skipIx7 p a))) := by
  cases a <;> cases b <;>
    simp only [get6, restrict7to6Alt, get7_diag, bool_xor_self] <;>
    try rfl
  all_goals
    rw [get7_symm q, bool_xor_comm (getBit7 _ _ _ _ _ _ _ _ && _)]

theorem alt6ToMat_restrict7to6Alt (q : Alt7) (L : Fin 128) (a b : Fin 6) :
    alt6ToMat (restrict7to6Alt q L.val) a b = restrictAltMat 6 (alt7ToMat q) L.val a b := by
  unfold alt6ToMat alt7ToMat restrictAltMat
  rw [get6_restrict7to6Alt_gen q L.val (toIx6 a) (toIx6 b)]
  dsimp only
  rw [msb7Bools_eq L, skipIx7_eq, skipIx7_eq, getBit7_eq L, getBit7_eq L]

theorem get5_restrict6to5Alt_gen (q : Alt6) (L : Nat) (a b : Ix5) :
    let b0 := L % 2 == 1; let l1 := L / 2
    let b1 := l1 % 2 == 1; let l2 := l1 / 2
    let b2 := l2 % 2 == 1; let l3 := l2 / 2
    let b3 := l3 % 2 == 1; let l4 := l3 / 2
    let b4 := l4 % 2 == 1; let b5 := (l4 / 2) % 2 == 1
    let p := msb6Bools b0 b1 b2 b3 b4 b5
    let gm := getBit6 b0 b1 b2 b3 b4 b5
    get5 (restrict6to5Alt q L) a b =
    xor (get6 q (skipIx6 p a) (skipIx6 p b))
        (xor (gm (skipIx6 p a) && get6 q p (skipIx6 p b))
             (gm (skipIx6 p b) && get6 q p (skipIx6 p a))) := by
  cases a <;> cases b <;>
    simp only [get5, restrict6to5Alt, get6_diag, bool_xor_self] <;>
    try rfl
  all_goals
    rw [get6_symm q, bool_xor_comm (getBit6 _ _ _ _ _ _ _ && _)]

theorem alt5ToMat_restrict6to5Alt (q : Alt6) (L : Fin 64) (a b : Fin 5) :
    alt5ToMat (restrict6to5Alt q L.val) a b = restrictAltMat 5 (alt6ToMat q) L.val a b := by
  unfold alt5ToMat alt6ToMat restrictAltMat
  rw [get5_restrict6to5Alt_gen q L.val (toIx5 a) (toIx5 b)]
  dsimp only
  rw [msb6Bools_eq L, skipIx6_eq, skipIx6_eq, getBit6_eq L, getBit6_eq L]

/-! ### Reflection Verifier for `m = 4, n = 6` (`CertL2`) -/

def get4Bools (u0 u1 u2 u3 : Bool) : Ix4 → Bool
  | .i0 => u0 | .i1 => u1 | .i2 => u2 | .i3 => u3

def oddW4 (u0 u1 u2 u3 : Bool) (piv : Ix4) (a b c : Bool) : Bool × Bool × Bool × Bool :=
  match piv with
  | .i0 => (!(xor (u1 && a) (xor (u2 && b) (u3 && c))), a, b, c)
  | .i1 => (a, !(xor (u0 && a) (xor (u2 && b) (u3 && c))), b, c)
  | .i2 => (a, b, !(xor (u0 && a) (xor (u1 && b) (u3 && c))), c)
  | .i3 => (a, b, c, !(xor (u0 && a) (xor (u1 && b) (u2 && c))))

def combEntry4 (w0 w1 w2 w3 : Bool) (r0 r1 r2 r3 : Alt6) (x y : Ix6) : Bool :=
  xor (xor (w0 && get6 r0 x y) (w1 && get6 r1 x y))
      (xor (w2 && get6 r2 x y) (w3 && get6 r3 x y))

def checkPf4L2 (w : Bool × Bool × Bool × Bool) (r0 r1 r2 r3 : Alt6) (t : Quad4Ix6) : Bool :=
  let (w0, w1, w2, w3) := w
  let e01 := combEntry4 w0 w1 w2 w3 r0 r1 r2 r3 t.v0 t.v1
  let e02 := combEntry4 w0 w1 w2 w3 r0 r1 r2 r3 t.v0 t.v2
  let e03 := combEntry4 w0 w1 w2 w3 r0 r1 r2 r3 t.v0 t.v3
  let e12 := combEntry4 w0 w1 w2 w3 r0 r1 r2 r3 t.v1 t.v2
  let e13 := combEntry4 w0 w1 w2 w3 r0 r1 r2 r3 t.v1 t.v3
  let e23 := combEntry4 w0 w1 w2 w3 r0 r1 r2 r3 t.v2 t.v3
  pf4 e01 e02 e03 e12 e13 e23

def checkMatInv4 (s00 s01 s02 s03 s10 s11 s12 s13 s20 s21 s22 s23 s30 s31 s32 s33 : Bool)
    (invNat : Nat) : Bool :=
  let i00 := invNat % 2 == 1; let n1 := invNat / 2
  let i01 := n1 % 2 == 1; let n2 := n1 / 2
  let i02 := n2 % 2 == 1; let n3 := n2 / 2
  let i03 := n3 % 2 == 1; let n4 := n3 / 2
  let i10 := n4 % 2 == 1; let n5 := n4 / 2
  let i11 := n5 % 2 == 1; let n6 := n5 / 2
  let i12 := n6 % 2 == 1; let n7 := n6 / 2
  let i13 := n7 % 2 == 1; let n8 := n7 / 2
  let i20 := n8 % 2 == 1; let n9 := n8 / 2
  let i21 := n9 % 2 == 1; let n10 := n9 / 2
  let i22 := n10 % 2 == 1; let n11 := n10 / 2
  let i23 := n11 % 2 == 1; let n12 := n11 / 2
  let i30 := n12 % 2 == 1; let n13 := n12 / 2
  let i31 := n13 % 2 == 1; let n14 := n13 / 2
  let i32 := n14 % 2 == 1; let i33 := (n14 / 2) % 2 == 1
  let d := fun a0 a1 a2 a3 b0 b1 b2 b3 =>
    xor (xor (a0 && b0) (a1 && b1)) (xor (a2 && b2) (a3 && b3))
  d s00 s01 s02 s03 i00 i10 i20 i30 &&
  !(d s00 s01 s02 s03 i01 i11 i21 i31) &&
  !(d s00 s01 s02 s03 i02 i12 i22 i32) &&
  !(d s00 s01 s02 s03 i03 i13 i23 i33) &&
  !(d s10 s11 s12 s13 i00 i10 i20 i30) &&
  d s10 s11 s12 s13 i01 i11 i21 i31 &&
  !(d s10 s11 s12 s13 i02 i12 i22 i32) &&
  !(d s10 s11 s12 s13 i03 i13 i23 i33) &&
  !(d s20 s21 s22 s23 i00 i10 i20 i30) &&
  !(d s20 s21 s22 s23 i01 i11 i21 i31) &&
  d s20 s21 s22 s23 i02 i12 i22 i32 &&
  !(d s20 s21 s22 s23 i03 i13 i23 i33) &&
  !(d s30 s31 s32 s33 i00 i10 i20 i30) &&
  !(d s30 s31 s32 s33 i01 i11 i21 i31) &&
  !(d s30 s31 s32 s33 i02 i12 i22 i32) &&
  d s30 s31 s32 s33 i03 i13 i23 i33

def checkCertL2 (q0 q1 q2 q3 : Alt7) (L2 : Nat) (c : CertL2) : Bool :=
  let r0 := restrict7to6Alt q0 L2
  let r1 := restrict7to6Alt q1 L2
  let r2 := restrict7to6Alt q2 L2
  let r3 := restrict7to6Alt q3 L2
  let hLin := checkMatInv4
    (get6 r0 c.p0.a c.p0.b) (get6 r0 c.p1.a c.p1.b) (get6 r0 c.p2.a c.p2.b) (get6 r0 c.p3.a c.p3.b)
    (get6 r1 c.p0.a c.p0.b) (get6 r1 c.p1.a c.p1.b) (get6 r1 c.p2.a c.p2.b) (get6 r1 c.p3.a c.p3.b)
    (get6 r2 c.p0.a c.p0.b) (get6 r2 c.p1.a c.p1.b) (get6 r2 c.p2.a c.p2.b) (get6 r2 c.p3.a c.p3.b)
    (get6 r3 c.p0.a c.p0.b) (get6 r3 c.p1.a c.p1.b) (get6 r3 c.p2.a c.p2.b) (get6 r3 c.p3.a c.p3.b)
    c.invLin
  hLin &&
  get4Bools c.u0 c.u1 c.u2 c.u3 c.piv &&
  checkPf4L2 (oddW4 c.u0 c.u1 c.u2 c.u3 c.piv false false false) r0 r1 r2 r3 c.t0 &&
  checkPf4L2 (oddW4 c.u0 c.u1 c.u2 c.u3 c.piv true  false false) r0 r1 r2 r3 c.t1 &&
  checkPf4L2 (oddW4 c.u0 c.u1 c.u2 c.u3 c.piv false true  false) r0 r1 r2 r3 c.t2 &&
  checkPf4L2 (oddW4 c.u0 c.u1 c.u2 c.u3 c.piv true  true  false) r0 r1 r2 r3 c.t3 &&
  checkPf4L2 (oddW4 c.u0 c.u1 c.u2 c.u3 c.piv false false true ) r0 r1 r2 r3 c.t4 &&
  checkPf4L2 (oddW4 c.u0 c.u1 c.u2 c.u3 c.piv true  false true ) r0 r1 r2 r3 c.t5 &&
  checkPf4L2 (oddW4 c.u0 c.u1 c.u2 c.u3 c.piv false true  true ) r0 r1 r2 r3 c.t6 &&
  checkPf4L2 (oddW4 c.u0 c.u1 c.u2 c.u3 c.piv true  true  true ) r0 r1 r2 r3 c.t7

def checkTreeL2 (q0 q1 q2 q3 : Alt7) (allowNone : Nat → Bool) :
    (depth pfx : Nat) → BinTree (Option CertL2) → Bool
  | 0, pfx, .leaf none => allowNone pfx
  | 0, pfx, .leaf (some c) => checkCertL2 q0 q1 q2 q3 pfx c
  | d + 1, pfx, .node l r =>
    checkTreeL2 q0 q1 q2 q3 allowNone d pfx l &&
    checkTreeL2 q0 q1 q2 q3 allowNone d (pfx + 2 ^ d) r
  | _, _, _ => false

theorem bool_and_eq_true_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp at h ⊢

theorem checkMatInv4_sound (S : F2Matrix 4 4) (invNat : Nat)
    (h : checkMatInv4
      (S ⟨0, by omega⟩ ⟨0, by omega⟩) (S ⟨0, by omega⟩ ⟨1, by omega⟩) (S ⟨0, by omega⟩ ⟨2, by omega⟩) (S ⟨0, by omega⟩ ⟨3, by omega⟩)
      (S ⟨1, by omega⟩ ⟨0, by omega⟩) (S ⟨1, by omega⟩ ⟨1, by omega⟩) (S ⟨1, by omega⟩ ⟨2, by omega⟩) (S ⟨1, by omega⟩ ⟨3, by omega⟩)
      (S ⟨2, by omega⟩ ⟨0, by omega⟩) (S ⟨2, by omega⟩ ⟨1, by omega⟩) (S ⟨2, by omega⟩ ⟨2, by omega⟩) (S ⟨2, by omega⟩ ⟨3, by omega⟩)
      (S ⟨3, by omega⟩ ⟨0, by omega⟩) (S ⟨3, by omega⟩ ⟨1, by omega⟩) (S ⟨3, by omega⟩ ⟨2, by omega⟩) (S ⟨3, by omega⟩ ⟨3, by omega⟩)
      invNat = true) :
    ∃ inv : F2Matrix 4 4, ∀ r b : Fin 4, xorSum 4 (fun a => S r a && inv a b) = decide (r = b) := by
  let i00 := invNat % 2 == 1; let n1 := invNat / 2
  let i01 := n1 % 2 == 1; let n2 := n1 / 2
  let i02 := n2 % 2 == 1; let n3 := n2 / 2
  let i03 := n3 % 2 == 1; let n4 := n3 / 2
  let i10 := n4 % 2 == 1; let n5 := n4 / 2
  let i11 := n5 % 2 == 1; let n6 := n5 / 2
  let i12 := n6 % 2 == 1; let n7 := n6 / 2
  let i13 := n7 % 2 == 1; let n8 := n7 / 2
  let i20 := n8 % 2 == 1; let n9 := n8 / 2
  let i21 := n9 % 2 == 1; let n10 := n9 / 2
  let i22 := n10 % 2 == 1; let n11 := n10 / 2
  let i23 := n11 % 2 == 1; let n12 := n11 / 2
  let i30 := n12 % 2 == 1; let n13 := n12 / 2
  let i31 := n13 % 2 == 1; let n14 := n13 / 2
  let i32 := n14 % 2 == 1; let i33 := (n14 / 2) % 2 == 1
  let inv : F2Matrix 4 4 := fun a b =>
    match a.val, b.val with
    | 0, 0 => i00 | 0, 1 => i01 | 0, 2 => i02 | 0, 3 => i03
    | 1, 0 => i10 | 1, 1 => i11 | 1, 2 => i12 | 1, 3 => i13
    | 2, 0 => i20 | 2, 1 => i21 | 2, 2 => i22 | 2, 3 => i23
    | _, 0 => i30 | _, 1 => i31 | _, 2 => i32 | _, _ => i33
  refine ⟨inv, fun ⟨r, hr⟩ ⟨b, hb⟩ => ?_⟩
  unfold checkMatInv4 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  have hxor4 : ∀ (x0 x1 x2 x3 : Bool),
      xor (xor (xor (xor false x0) x1) x2) x3 = xor (xor x0 x1) (xor x2 x3) := by decide
  match r, b with
  | 0, 0 => simp only [xorSum, inv, hxor4]; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  | 0, 1 => simp only [xorSum, inv, hxor4]; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 0, 2 => simp only [xorSum, inv, hxor4]; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 0, 3 => simp only [xorSum, inv, hxor4]; exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 1, 0 => simp only [xorSum, inv, hxor4]; exact h.1.1.1.1.1.1.1.1.1.1.1.2
  | 1, 1 => simp only [xorSum, inv, hxor4]; exact h.1.1.1.1.1.1.1.1.1.1.2
  | 1, 2 => simp only [xorSum, inv, hxor4]; exact h.1.1.1.1.1.1.1.1.1.2
  | 1, 3 => simp only [xorSum, inv, hxor4]; exact h.1.1.1.1.1.1.1.1.2
  | 2, 0 => simp only [xorSum, inv, hxor4]; exact h.1.1.1.1.1.1.1.2
  | 2, 1 => simp only [xorSum, inv, hxor4]; exact h.1.1.1.1.1.1.2
  | 2, 2 => simp only [xorSum, inv, hxor4]; exact h.1.1.1.1.1.2
  | 2, 3 => simp only [xorSum, inv, hxor4]; exact h.1.1.1.1.2
  | 3, 0 => simp only [xorSum, inv, hxor4]; exact h.1.1.1.2
  | 3, 1 => simp only [xorSum, inv, hxor4]; exact h.1.1.2
  | 3, 2 => simp only [xorSum, inv, hxor4]; exact h.1.2
  | 3, 3 => simp only [xorSum, inv, hxor4]; exact h.2

theorem checkCertL2_sound {F : Fin 4 → BitString 7 → Bool} (q0 q1 q2 q3 : Alt7)
    (hQ : ∀ r : Fin 4, ∃ Q : QuadPoly 7, (∀ x, F r x = evalQuad Q x) ∧
      altMat Q = alt7ToMat (match r.val with | 0 => q0 | 1 => q1 | 2 => q2 | _ => q3))
    (L2 : Fin 128) (c : CertL2) (hcheck : checkCertL2 q0 q1 q2 q3 L2.val c = true) :
    ¬ HasMC (fun r y => F r (evalAffine (hyperplaneMap 6 L2.val false) y)) 4 := by
  let r0 := restrict7to6Alt q0 L2.val
  let r1 := restrict7to6Alt q1 L2.val
  let r2 := restrict7to6Alt q2 L2.val
  let r3 := restrict7to6Alt q3 L2.val
  let rArr : Fin 4 → Alt6 := fun idx => match idx.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3
  let A : Fin 4 → F2Matrix 6 6 := fun idx => alt6ToMat (rArr idx)
  have hQ6 : ∀ r : Fin 4, ∃ Q6 : QuadPoly 6,
      (∀ y, F r (evalAffine (hyperplaneMap 6 L2.val false) y) = evalQuad Q6 y) ∧ altMat Q6 = A r := by
    intro r
    obtain ⟨Q7, hQ7_ev, hQ7_alt⟩ := hQ r
    obtain ⟨Q6, hQ6_ev, hQ6_alt⟩ := altMat_hyperplaneMap (n := 6) (L := L2.val) false Q7
    refine ⟨Q6, fun y => (hQ7_ev _).trans (hQ6_ev y), ?_⟩
    rw [hQ6_alt, hQ7_alt]
    funext a b
    unfold A rArr
    match r with
    | ⟨0, _⟩ => exact (alt6ToMat_restrict7to6Alt q0 L2 a b).symm
    | ⟨1, _⟩ => exact (alt6ToMat_restrict7to6Alt q1 L2 a b).symm
    | ⟨2, _⟩ => exact (alt6ToMat_restrict7to6Alt q2 L2 a b).symm
    | ⟨3, _⟩ => exact (alt6ToMat_restrict7to6Alt q3 L2 a b).symm
  unfold checkCertL2 at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hLin, hPiv⟩, hp0⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hp5⟩, hp6⟩, hp7⟩ := hcheck
  let pi : Fin 4 → Fin 6 := fun a => match a.val with
    | 0 => fromIx6 c.p0.a | 1 => fromIx6 c.p1.a | 2 => fromIx6 c.p2.a | _ => fromIx6 c.p3.a
  let qi : Fin 4 → Fin 6 := fun a => match a.val with
    | 0 => fromIx6 c.p0.b | 1 => fromIx6 c.p1.b | 2 => fromIx6 c.p2.b | _ => fromIx6 c.p3.b
  have hS_eq : ∀ r a : Fin 4, A r (pi a) (qi a) =
      get6 (rArr r) (match a.val with | 0 => c.p0.a | 1 => c.p1.a | 2 => c.p2.a | _ => c.p3.a)
                    (match a.val with | 0 => c.p0.b | 1 => c.p1.b | 2 => c.p2.b | _ => c.p3.b) := by
    intro r a; unfold A alt6ToMat
    match a with
    | ⟨0, _⟩ => simp only [pi, qi, toIx6_fromIx6]
    | ⟨1, _⟩ => simp only [pi, qi, toIx6_fromIx6]
    | ⟨2, _⟩ => simp only [pi, qi, toIx6_fromIx6]
    | ⟨3, _⟩ => simp only [pi, qi, toIx6_fromIx6]
  have hLin' : checkMatInv4
      (A ⟨0, by omega⟩ (pi ⟨0, by omega⟩) (qi ⟨0, by omega⟩))
      (A ⟨0, by omega⟩ (pi ⟨1, by omega⟩) (qi ⟨1, by omega⟩))
      (A ⟨0, by omega⟩ (pi ⟨2, by omega⟩) (qi ⟨2, by omega⟩))
      (A ⟨0, by omega⟩ (pi ⟨3, by omega⟩) (qi ⟨3, by omega⟩))
      (A ⟨1, by omega⟩ (pi ⟨0, by omega⟩) (qi ⟨0, by omega⟩))
      (A ⟨1, by omega⟩ (pi ⟨1, by omega⟩) (qi ⟨1, by omega⟩))
      (A ⟨1, by omega⟩ (pi ⟨2, by omega⟩) (qi ⟨2, by omega⟩))
      (A ⟨1, by omega⟩ (pi ⟨3, by omega⟩) (qi ⟨3, by omega⟩))
      (A ⟨2, by omega⟩ (pi ⟨0, by omega⟩) (qi ⟨0, by omega⟩))
      (A ⟨2, by omega⟩ (pi ⟨1, by omega⟩) (qi ⟨1, by omega⟩))
      (A ⟨2, by omega⟩ (pi ⟨2, by omega⟩) (qi ⟨2, by omega⟩))
      (A ⟨2, by omega⟩ (pi ⟨3, by omega⟩) (qi ⟨3, by omega⟩))
      (A ⟨3, by omega⟩ (pi ⟨0, by omega⟩) (qi ⟨0, by omega⟩))
      (A ⟨3, by omega⟩ (pi ⟨1, by omega⟩) (qi ⟨1, by omega⟩))
      (A ⟨3, by omega⟩ (pi ⟨2, by omega⟩) (qi ⟨2, by omega⟩))
      (A ⟨3, by omega⟩ (pi ⟨3, by omega⟩) (qi ⟨3, by omega⟩)) c.invLin = true := by
    simp only [hS_eq]; exact hLin
  obtain ⟨inv, hinv⟩ := checkMatInv4_sound (fun r a => A r (pi a) (qi a)) c.invLin hLin'
  have hIndep := linIndepModAffine_of_inv_submatrix A pi qi inv hinv hQ6
  let u : Fin 4 → Bool := fun r => get4Bools c.u0 c.u1 c.u2 c.u3 (toIx4 r)
  have hu : ∃ r0 : Fin 4, u r0 = true := by
    refine ⟨fromIx4 c.piv, ?_⟩
    unfold u
    cases hp : c.piv <;> simp [fromIx4, toIx4, hp] at hPiv ⊢ <;> exact hPiv
  apply mc_gt_of_altMat_rigidity A hQ6 hIndep u hu
  intro w hw
  have hdiag : ∀ i : Fin 6, xorSum 4 (fun r => w r && A r i i) = false := by
    intro i
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero 4)
    intro r; unfold A alt6ToMat; rw [get6_diag, bool_and_false]
  have hsymm : ∀ i j : Fin 6, xorSum 4 (fun r => w r && A r i j) = xorSum 4 (fun r => w r && A r j i) := by
    intro i j
    apply xorSum_congr; intro r; unfold A alt6ToMat; rw [get6_symm]
  have hcomb_eq : ∀ x y : Ix6,
      xorSum 4 (fun r => w r && A r (fromIx6 x) (fromIx6 y)) =
      combEntry4 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨2, by omega⟩) (w ⟨3, by omega⟩) r0 r1 r2 r3 x y := by
    intro x y
    unfold combEntry4 A alt6ToMat
    simp only [xorSum, toIx6_fromIx6, rArr]
    have h4 : ∀ (z0 z1 z2 z3 : Bool),
        xor (xor (xor (xor false z0) z1) z2) z3 = xor (xor z0 z1) (xor z2 z3) := by decide
    exact h4 _ _ _ _
  have hkill : ∀ (t : Quad4Ix6),
      checkPf4L2 (w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨2, by omega⟩, w ⟨3, by omega⟩) r0 r1 r2 r3 t = true →
      ¬ HasF2Factor (fun i j => xorSum 4 (fun r => w r && A r i j)) 2 := by
    intro t ht
    apply not_hasF2Factor2_of_pfaffian hdiag hsymm (fromIx6 t.v0) (fromIx6 t.v1) (fromIx6 t.v2) (fromIx6 t.v3)
    simp only [hcomb_eq]
    exact ht
  have hw_bool : xor (xor (c.u0 && w ⟨0, by omega⟩) (c.u1 && w ⟨1, by omega⟩))
                     (xor (c.u2 && w ⟨2, by omega⟩) (c.u3 && w ⟨3, by omega⟩)) = true := by
    simp only [xorSum, u, toIx4, get4Bools] at hw
    have h4 : ∀ (z0 z1 z2 z3 : Bool),
        xor (xor (xor (xor false z0) z1) z2) z3 = xor (xor z0 z1) (xor z2 z3) := by decide
    rw [← h4]; exact hw
  have hodd4_ex : ∀ (u0 u1 u2 u3 : Bool) (piv : Ix4) (w0 w1 w2 w3 : Bool),
      get4Bools u0 u1 u2 u3 piv = true →
      xor (xor (u0 && w0) (u1 && w1)) (xor (u2 && w2) (u3 && w3)) = true →
      (w0, w1, w2, w3) = oddW4 u0 u1 u2 u3 piv false false false ∨
      (w0, w1, w2, w3) = oddW4 u0 u1 u2 u3 piv true  false false ∨
      (w0, w1, w2, w3) = oddW4 u0 u1 u2 u3 piv false true  false ∨
      (w0, w1, w2, w3) = oddW4 u0 u1 u2 u3 piv true  true  false ∨
      (w0, w1, w2, w3) = oddW4 u0 u1 u2 u3 piv false false true ∨
      (w0, w1, w2, w3) = oddW4 u0 u1 u2 u3 piv true  false true ∨
      (w0, w1, w2, w3) = oddW4 u0 u1 u2 u3 piv false true  true ∨
      (w0, w1, w2, w3) = oddW4 u0 u1 u2 u3 piv true  true  true := by
    intro u0 u1 u2 u3 piv w0 w1 w2 w3
    cases piv <;> revert u0 u1 u2 u3 w0 w1 w2 w3 <;> decide
  have hmatch := hodd4_ex c.u0 c.u1 c.u2 c.u3 c.piv
    (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨2, by omega⟩) (w ⟨3, by omega⟩) hPiv hw_bool
  rcases hmatch with h | h | h | h | h | h | h | h
  · exact hkill c.t0 (h ▸ hp0)
  · exact hkill c.t1 (h ▸ hp1)
  · exact hkill c.t2 (h ▸ hp2)
  · exact hkill c.t3 (h ▸ hp3)
  · exact hkill c.t4 (h ▸ hp4)
  · exact hkill c.t5 (h ▸ hp5)
  · exact hkill c.t6 (h ▸ hp6)
  · exact hkill c.t7 (h ▸ hp7)

theorem checkTreeL2_sound_aux {F : Fin 4 → BitString 7 → Bool} (q0 q1 q2 q3 : Alt7)
    (hQ : ∀ r : Fin 4, ∃ Q : QuadPoly 7, (∀ x, F r x = evalQuad Q x) ∧
      altMat Q = alt7ToMat (match r.val with | 0 => q0 | 1 => q1 | 2 => q2 | _ => q3))
    (allowNone : Nat → Bool) :
    ∀ (d pfx : Nat) (t : BinTree (Option CertL2)),
      checkTreeL2 q0 q1 q2 q3 allowNone d pfx t = true →
      ∀ (off : Nat), off < 2 ^ d → pfx + off < 128 → allowNone (pfx + off) = false →
        ¬ HasMC (fun r y => F r (evalAffine (hyperplaneMap 6 (pfx + off) false) y)) 4
  | 0, pfx, .leaf none, h, off, hoff, _, hdis => by
    have ho : off = 0 := by simp at hoff; omega
    subst ho
    simp only [checkTreeL2, Nat.add_zero] at h hdis
    rw [h] at hdis; cases hdis
  | 0, pfx, .leaf (some c), h, off, hoff, hlt, _ => by
    have ho : off = 0 := by simp at hoff; omega
    subst ho
    simp only [checkTreeL2, Nat.add_zero] at h hlt ⊢
    exact checkCertL2_sound q0 q1 q2 q3 hQ ⟨pfx, hlt⟩ c h
  | 0, _, .node _ _, h, _, _, _, _ => by cases h
  | d + 1, pfx, .leaf _, h, _, _, _, _ => by cases h
  | d + 1, pfx, .node l r, h, off, hoff, hlt, hdis => by
    simp only [checkTreeL2, Bool.and_eq_true] at h
    by_cases hside : off < 2 ^ d
    · exact checkTreeL2_sound_aux q0 q1 q2 q3 hQ allowNone d pfx l h.1 off hside hlt hdis
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
        rw [Nat.pow_succ, Nat.mul_two]
      have hoff' : off - 2 ^ d < 2 ^ d := by omega
      have hsum : pfx + 2 ^ d + (off - 2 ^ d) = pfx + off := by omega
      have hlt' : pfx + 2 ^ d + (off - 2 ^ d) < 128 := hsum.symm ▸ hlt
      have hdis' : allowNone (pfx + 2 ^ d + (off - 2 ^ d)) = false := hsum.symm ▸ hdis
      have hres := checkTreeL2_sound_aux q0 q1 q2 q3 hQ allowNone d (pfx + 2 ^ d) r h.2 (off - 2 ^ d) hoff' hlt' hdis'
      rw [hsum] at hres
      exact hres

theorem checkTreeL2_sound {F : Fin 4 → BitString 7 → Bool} (q0 q1 q2 q3 : Alt7)
    (hQ : ∀ r : Fin 4, ∃ Q : QuadPoly 7, (∀ x, F r x = evalQuad Q x) ∧
      altMat Q = alt7ToMat (match r.val with | 0 => q0 | 1 => q1 | 2 => q2 | _ => q3))
    (allowNone : Nat → Bool) (t : BinTree (Option CertL2))
    (h : checkTreeL2 q0 q1 q2 q3 allowNone 7 0 t = true) :
    ∀ L2 : Fin 128, allowNone L2.val = false →
      ¬ HasMC (fun r y => F r (evalAffine (hyperplaneMap 6 L2.val false) y)) 4 := by
  intro L2 hdis
  have hres := checkTreeL2_sound_aux q0 q1 q2 q3 hQ allowNone 7 0 t h L2.val L2.isLt
    (by simp [L2.isLt]) (by simpa using hdis)
  simpa using hres

/-! ### Reflection Verifier for `m = 3, n = 5` (`CertL3`, `2 × 3` Minors) -/

def get3Bools (u0 u1 u2 : Bool) : Ix3 → Bool
  | .i0 => u0 | .i1 => u1 | .i2 => u2

def oddW3 (u0 u1 u2 : Bool) (piv : Ix3) (a b : Bool) : Bool × Bool × Bool :=
  match piv with
  | .i0 => (!(xor (u1 && a) (u2 && b)), a, b)
  | .i1 => (a, !(xor (u0 && a) (u2 && b)), b)
  | .i2 => (a, b, !(xor (u0 && a) (u1 && b)))

def combEntry3 (w0 w1 w2 : Bool) (r0 r1 r2 : Alt5) (x y : Ix5) : Bool :=
  xor (xor (w0 && get5 r0 x y) (w1 && get5 r1 x y)) (w2 && get5 r2 x y)

def checkPf4L3 (w : Bool × Bool × Bool) (r0 r1 r2 : Alt5) (t : Quad4Ix5) : Bool :=
  let (w0, w1, w2) := w
  let e01 := combEntry3 w0 w1 w2 r0 r1 r2 t.v0 t.v1
  let e02 := combEntry3 w0 w1 w2 r0 r1 r2 t.v0 t.v2
  let e03 := combEntry3 w0 w1 w2 r0 r1 r2 t.v0 t.v3
  let e12 := combEntry3 w0 w1 w2 r0 r1 r2 t.v1 t.v2
  let e13 := combEntry3 w0 w1 w2 r0 r1 r2 t.v1 t.v3
  let e23 := combEntry3 w0 w1 w2 r0 r1 r2 t.v2 t.v3
  pf4 e01 e02 e03 e12 e13 e23

def checkMatInv3 (s00 s01 s02 s10 s11 s12 s20 s21 s22 : Bool) (invNat : Nat) : Bool :=
  let i00 := invNat % 2 == 1; let n1 := invNat / 2
  let i01 := n1 % 2 == 1; let n2 := n1 / 2
  let i02 := n2 % 2 == 1; let n3 := n2 / 2
  let i10 := n3 % 2 == 1; let n4 := n3 / 2
  let i11 := n4 % 2 == 1; let n5 := n4 / 2
  let i12 := n5 % 2 == 1; let n6 := n5 / 2
  let i20 := n6 % 2 == 1; let n7 := n6 / 2
  let i21 := n7 % 2 == 1; let i22 := (n7 / 2) % 2 == 1
  let d := fun a0 a1 a2 b0 b1 b2 => xor (xor (a0 && b0) (a1 && b1)) (a2 && b2)
  d s00 s01 s02 i00 i10 i20 &&
  !(d s00 s01 s02 i01 i11 i21) &&
  !(d s00 s01 s02 i02 i12 i22) &&
  !(d s10 s11 s12 i00 i10 i20) &&
  d s10 s11 s12 i01 i11 i21 &&
  !(d s10 s11 s12 i02 i12 i22) &&
  !(d s20 s21 s22 i00 i10 i20) &&
  !(d s20 s21 s22 i01 i11 i21) &&
  d s20 s21 s22 i02 i12 i22

def checkCertL3 (q0 q1 q2 : Alt6) (L3 : Nat) (c : CertL3) : Bool :=
  let r0 := restrict6to5Alt q0 L3
  let r1 := restrict6to5Alt q1 L3
  let r2 := restrict6to5Alt q2 L3
  let hLin := checkMatInv3
    (get5 r0 c.p0.a c.p0.b) (get5 r0 c.p1.a c.p1.b) (get5 r0 c.p2.a c.p2.b)
    (get5 r1 c.p0.a c.p0.b) (get5 r1 c.p1.a c.p1.b) (get5 r1 c.p2.a c.p2.b)
    (get5 r2 c.p0.a c.p0.b) (get5 r2 c.p1.a c.p1.b) (get5 r2 c.p2.a c.p2.b)
    c.invLin
  hLin &&
  get3Bools c.u0 c.u1 c.u2 c.piv &&
  checkPf4L3 (oddW3 c.u0 c.u1 c.u2 c.piv false false) r0 r1 r2 c.t0 &&
  checkPf4L3 (oddW3 c.u0 c.u1 c.u2 c.piv true  false) r0 r1 r2 c.t1 &&
  checkPf4L3 (oddW3 c.u0 c.u1 c.u2 c.piv false true ) r0 r1 r2 c.t2 &&
  checkPf4L3 (oddW3 c.u0 c.u1 c.u2 c.piv true  true ) r0 r1 r2 c.t3

def checkTreeL3 (q0 q1 q2 : Alt6) (allowNone : Nat → Bool) :
    (depth pfx : Nat) → BinTree (Option CertL3) → Bool
  | 0, pfx, .leaf none => allowNone pfx
  | 0, pfx, .leaf (some c) => checkCertL3 q0 q1 q2 pfx c
  | d + 1, pfx, .node l r =>
    checkTreeL3 q0 q1 q2 allowNone d pfx l &&
    checkTreeL3 q0 q1 q2 allowNone d (pfx + 2 ^ d) r
  | _, _, _ => false

theorem checkMatInv3_sound (S : F2Matrix 3 3) (invNat : Nat)
    (h : checkMatInv3
      (S ⟨0, by omega⟩ ⟨0, by omega⟩) (S ⟨0, by omega⟩ ⟨1, by omega⟩) (S ⟨0, by omega⟩ ⟨2, by omega⟩)
      (S ⟨1, by omega⟩ ⟨0, by omega⟩) (S ⟨1, by omega⟩ ⟨1, by omega⟩) (S ⟨1, by omega⟩ ⟨2, by omega⟩)
      (S ⟨2, by omega⟩ ⟨0, by omega⟩) (S ⟨2, by omega⟩ ⟨1, by omega⟩) (S ⟨2, by omega⟩ ⟨2, by omega⟩)
      invNat = true) :
    ∃ inv : F2Matrix 3 3, ∀ r b : Fin 3, xorSum 3 (fun a => S r a && inv a b) = decide (r = b) := by
  let i00 := invNat % 2 == 1; let n1 := invNat / 2
  let i01 := n1 % 2 == 1; let n2 := n1 / 2
  let i02 := n2 % 2 == 1; let n3 := n2 / 2
  let i10 := n3 % 2 == 1; let n4 := n3 / 2
  let i11 := n4 % 2 == 1; let n5 := n4 / 2
  let i12 := n5 % 2 == 1; let n6 := n5 / 2
  let i20 := n6 % 2 == 1; let n7 := n6 / 2
  let i21 := n7 % 2 == 1; let i22 := (n7 / 2) % 2 == 1
  let inv : F2Matrix 3 3 := fun a b =>
    match a.val, b.val with
    | 0, 0 => i00 | 0, 1 => i01 | 0, 2 => i02
    | 1, 0 => i10 | 1, 1 => i11 | 1, 2 => i12
    | _, 0 => i20 | _, 1 => i21 | _, _ => i22
  refine ⟨inv, fun ⟨r, hr⟩ ⟨b, hb⟩ => ?_⟩
  unfold checkMatInv3 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  have hxor3 : ∀ (x0 x1 x2 : Bool), xor (xor (xor false x0) x1) x2 = xor (xor x0 x1) x2 := by decide
  match r, b with
  | 0, 0 => simp only [xorSum, inv, hxor3]; exact h.1.1.1.1.1.1.1.1
  | 0, 1 => simp only [xorSum, inv, hxor3]; exact h.1.1.1.1.1.1.1.2
  | 0, 2 => simp only [xorSum, inv, hxor3]; exact h.1.1.1.1.1.1.2
  | 1, 0 => simp only [xorSum, inv, hxor3]; exact h.1.1.1.1.1.2
  | 1, 1 => simp only [xorSum, inv, hxor3]; exact h.1.1.1.1.2
  | 1, 2 => simp only [xorSum, inv, hxor3]; exact h.1.1.1.2
  | 2, 0 => simp only [xorSum, inv, hxor3]; exact h.1.1.2
  | 2, 1 => simp only [xorSum, inv, hxor3]; exact h.1.2
  | 2, 2 => simp only [xorSum, inv, hxor3]; exact h.2

theorem checkCertL3_sound {F : Fin 3 → BitString 6 → Bool} (q0 q1 q2 : Alt6)
    (hQ : ∀ r : Fin 3, ∃ Q : QuadPoly 6, (∀ x, F r x = evalQuad Q x) ∧
      altMat Q = alt6ToMat (match r.val with | 0 => q0 | 1 => q1 | _ => q2))
    (L3 : Fin 64) (c : CertL3) (hcheck : checkCertL3 q0 q1 q2 L3.val c = true) :
    ¬ HasMC (fun r y => F r (evalAffine (hyperplaneMap 5 L3.val false) y)) 3 := by
  let r0 := restrict6to5Alt q0 L3.val
  let r1 := restrict6to5Alt q1 L3.val
  let r2 := restrict6to5Alt q2 L3.val
  let rArr : Fin 3 → Alt5 := fun idx => match idx.val with | 0 => r0 | 1 => r1 | _ => r2
  let A : Fin 3 → F2Matrix 5 5 := fun idx => alt5ToMat (rArr idx)
  have hQ5 : ∀ r : Fin 3, ∃ Q5 : QuadPoly 5,
      (∀ y, F r (evalAffine (hyperplaneMap 5 L3.val false) y) = evalQuad Q5 y) ∧ altMat Q5 = A r := by
    intro r
    obtain ⟨Q6, hQ6_ev, hQ6_alt⟩ := hQ r
    obtain ⟨Q5, hQ5_ev, hQ5_alt⟩ := altMat_hyperplaneMap (n := 5) (L := L3.val) false Q6
    refine ⟨Q5, fun y => (hQ6_ev _).trans (hQ5_ev y), ?_⟩
    rw [hQ5_alt, hQ6_alt]
    funext a b
    unfold A rArr
    match r with
    | ⟨0, _⟩ => exact (alt5ToMat_restrict6to5Alt q0 L3 a b).symm
    | ⟨1, _⟩ => exact (alt5ToMat_restrict6to5Alt q1 L3 a b).symm
    | ⟨2, _⟩ => exact (alt5ToMat_restrict6to5Alt q2 L3 a b).symm
  unfold checkCertL3 at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hLin, hPiv⟩, hp0⟩, hp1⟩, hp2⟩, hp3⟩ := hcheck
  let pi : Fin 3 → Fin 5 := fun a => match a.val with
    | 0 => fromIx5 c.p0.a | 1 => fromIx5 c.p1.a | _ => fromIx5 c.p2.a
  let qi : Fin 3 → Fin 5 := fun a => match a.val with
    | 0 => fromIx5 c.p0.b | 1 => fromIx5 c.p1.b | _ => fromIx5 c.p2.b
  have hS_eq : ∀ r a : Fin 3, A r (pi a) (qi a) =
      get5 (rArr r) (match a.val with | 0 => c.p0.a | 1 => c.p1.a | _ => c.p2.a)
                    (match a.val with | 0 => c.p0.b | 1 => c.p1.b | _ => c.p2.b) := by
    intro r a; unfold A alt5ToMat
    match a with
    | ⟨0, _⟩ => simp only [pi, qi, toIx5_fromIx5]
    | ⟨1, _⟩ => simp only [pi, qi, toIx5_fromIx5]
    | ⟨2, _⟩ => simp only [pi, qi, toIx5_fromIx5]
  have hLin' : checkMatInv3
      (A ⟨0, by omega⟩ (pi ⟨0, by omega⟩) (qi ⟨0, by omega⟩))
      (A ⟨0, by omega⟩ (pi ⟨1, by omega⟩) (qi ⟨1, by omega⟩))
      (A ⟨0, by omega⟩ (pi ⟨2, by omega⟩) (qi ⟨2, by omega⟩))
      (A ⟨1, by omega⟩ (pi ⟨0, by omega⟩) (qi ⟨0, by omega⟩))
      (A ⟨1, by omega⟩ (pi ⟨1, by omega⟩) (qi ⟨1, by omega⟩))
      (A ⟨1, by omega⟩ (pi ⟨2, by omega⟩) (qi ⟨2, by omega⟩))
      (A ⟨2, by omega⟩ (pi ⟨0, by omega⟩) (qi ⟨0, by omega⟩))
      (A ⟨2, by omega⟩ (pi ⟨1, by omega⟩) (qi ⟨1, by omega⟩))
      (A ⟨2, by omega⟩ (pi ⟨2, by omega⟩) (qi ⟨2, by omega⟩)) c.invLin = true := by
    simp only [hS_eq]; exact hLin
  obtain ⟨inv, hinv⟩ := checkMatInv3_sound (fun r a => A r (pi a) (qi a)) c.invLin hLin'
  have hIndep := linIndepModAffine_of_inv_submatrix A pi qi inv hinv hQ5
  let u : Fin 3 → Bool := fun r => get3Bools c.u0 c.u1 c.u2 (toIx3 r)
  have hu : ∃ r0 : Fin 3, u r0 = true := by
    refine ⟨fromIx3 c.piv, ?_⟩
    unfold u
    cases hp : c.piv <;> simp [fromIx3, toIx3, hp] at hPiv ⊢ <;> exact hPiv
  apply mc_gt_of_altMat_rigidity A hQ5 hIndep u hu
  intro w hw
  have hdiag : ∀ i : Fin 5, xorSum 3 (fun r => w r && A r i i) = false := by
    intro i
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero 3)
    intro r; unfold A alt5ToMat; rw [get5_diag, bool_and_false]
  have hsymm : ∀ i j : Fin 5, xorSum 3 (fun r => w r && A r i j) = xorSum 3 (fun r => w r && A r j i) := by
    intro i j
    apply xorSum_congr; intro r; unfold A alt5ToMat; rw [get5_symm]
  have hcomb_eq : ∀ x y : Ix5,
      xorSum 3 (fun r => w r && A r (fromIx5 x) (fromIx5 y)) =
      combEntry3 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨2, by omega⟩) r0 r1 r2 x y := by
    intro x y
    unfold combEntry3 A alt5ToMat
    simp only [xorSum, toIx5_fromIx5, rArr]
    have h3 : ∀ (z0 z1 z2 : Bool), xor (xor (xor false z0) z1) z2 = xor (xor z0 z1) z2 := by decide
    exact h3 _ _ _
  have hkill : ∀ (t : Quad4Ix5),
      checkPf4L3 (w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨2, by omega⟩) r0 r1 r2 t = true →
      ¬ HasF2Factor (fun i j => xorSum 3 (fun r => w r && A r i j)) 2 := by
    intro t ht
    apply not_hasF2Factor2_of_pfaffian hdiag hsymm (fromIx5 t.v0) (fromIx5 t.v1) (fromIx5 t.v2) (fromIx5 t.v3)
    simp only [hcomb_eq]
    exact ht
  have hw_bool : xor (xor (c.u0 && w ⟨0, by omega⟩) (c.u1 && w ⟨1, by omega⟩))
                     (c.u2 && w ⟨2, by omega⟩) = true := by
    simp only [xorSum, u, toIx3, get3Bools] at hw
    have h3 : ∀ (z0 z1 z2 : Bool), xor (xor (xor false z0) z1) z2 = xor (xor z0 z1) z2 := by decide
    rw [← h3]; exact hw
  have hodd3_ex : ∀ (u0 u1 u2 : Bool) (piv : Ix3) (w0 w1 w2 : Bool),
      get3Bools u0 u1 u2 piv = true →
      xor (xor (u0 && w0) (u1 && w1)) (u2 && w2) = true →
      (w0, w1, w2) = oddW3 u0 u1 u2 piv false false ∨
      (w0, w1, w2) = oddW3 u0 u1 u2 piv true  false ∨
      (w0, w1, w2) = oddW3 u0 u1 u2 piv false true ∨
      (w0, w1, w2) = oddW3 u0 u1 u2 piv true  true := by
    intro u0 u1 u2 piv w0 w1 w2
    cases piv <;> revert u0 u1 u2 w0 w1 w2 <;> decide
  have hmatch := hodd3_ex c.u0 c.u1 c.u2 c.piv
    (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨2, by omega⟩) hPiv hw_bool
  rcases hmatch with h | h | h | h
  · exact hkill c.t0 (h ▸ hp0)
  · exact hkill c.t1 (h ▸ hp1)
  · exact hkill c.t2 (h ▸ hp2)
  · exact hkill c.t3 (h ▸ hp3)

theorem checkTreeL3_sound_aux {F : Fin 3 → BitString 6 → Bool} (q0 q1 q2 : Alt6)
    (hQ : ∀ r : Fin 3, ∃ Q : QuadPoly 6, (∀ x, F r x = evalQuad Q x) ∧
      altMat Q = alt6ToMat (match r.val with | 0 => q0 | 1 => q1 | _ => q2))
    (allowNone : Nat → Bool) :
    ∀ (d pfx : Nat) (t : BinTree (Option CertL3)),
      checkTreeL3 q0 q1 q2 allowNone d pfx t = true →
      ∀ (off : Nat), off < 2 ^ d → pfx + off < 64 → allowNone (pfx + off) = false →
        ¬ HasMC (fun r y => F r (evalAffine (hyperplaneMap 5 (pfx + off) false) y)) 3
  | 0, pfx, .leaf none, h, off, hoff, _, hdis => by
    have ho : off = 0 := by simp at hoff; omega
    subst ho
    simp only [checkTreeL3, Nat.add_zero] at h hdis
    rw [h] at hdis; cases hdis
  | 0, pfx, .leaf (some c), h, off, hoff, hlt, _ => by
    have ho : off = 0 := by simp at hoff; omega
    subst ho
    simp only [checkTreeL3, Nat.add_zero] at h hlt ⊢
    exact checkCertL3_sound q0 q1 q2 hQ ⟨pfx, hlt⟩ c h
  | 0, _, .node _ _, h, _, _, _, _ => by cases h
  | d + 1, pfx, .leaf _, h, _, _, _, _ => by cases h
  | d + 1, pfx, .node l r, h, off, hoff, hlt, hdis => by
    simp only [checkTreeL3, Bool.and_eq_true] at h
    by_cases hside : off < 2 ^ d
    · exact checkTreeL3_sound_aux q0 q1 q2 hQ allowNone d pfx l h.1 off hside hlt hdis
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
      have hoff' : off - 2 ^ d < 2 ^ d := by omega
      have hsum : pfx + 2 ^ d + (off - 2 ^ d) = pfx + off := by omega
      have hlt' : pfx + 2 ^ d + (off - 2 ^ d) < 64 := hsum.symm ▸ hlt
      have hdis' : allowNone (pfx + 2 ^ d + (off - 2 ^ d)) = false := hsum.symm ▸ hdis
      have hres := checkTreeL3_sound_aux q0 q1 q2 hQ allowNone d (pfx + 2 ^ d) r h.2 (off - 2 ^ d) hoff' hlt' hdis'
      rw [hsum] at hres
      exact hres

theorem checkTreeL3_sound {F : Fin 3 → BitString 6 → Bool} (q0 q1 q2 : Alt6)
    (hQ : ∀ r : Fin 3, ∃ Q : QuadPoly 6, (∀ x, F r x = evalQuad Q x) ∧
      altMat Q = alt6ToMat (match r.val with | 0 => q0 | 1 => q1 | _ => q2))
    (allowNone : Nat → Bool) (t : BinTree (Option CertL3))
    (h : checkTreeL3 q0 q1 q2 allowNone 6 0 t = true) :
    ∀ L3 : Fin 64, allowNone L3.val = false →
      ¬ HasMC (fun r y => F r (evalAffine (hyperplaneMap 5 L3.val false) y)) 3 := by
  intro L3 hdis
  have hres := checkTreeL3_sound_aux q0 q1 q2 hQ allowNone 6 0 t h L3.val L3.isLt
    (by simp [L3.isLt]) (by simpa using hdis)
  simpa using hres

/-! ## Section 3: Exact `MM_2x2` Specification and Strassen 7-AND Witness -/

/-- Exact `2 × 2` binary matrix multiplication `P = A B` over `F_2`.
    Inputs `0..3 = A00, A01, A10, A11`, `4..7 = B00, B01, B10, B11`.
    Outputs `0..3 = P00, P01, P10, P11`. -/
def mm2x2Spec : Fin 4 → BitString 8 → Bool
  | ⟨0, _⟩, x => xor (x ⟨0, by omega⟩ && x ⟨4, by omega⟩) (x ⟨1, by omega⟩ && x ⟨6, by omega⟩)
  | ⟨1, _⟩, x => xor (x ⟨0, by omega⟩ && x ⟨5, by omega⟩) (x ⟨1, by omega⟩ && x ⟨7, by omega⟩)
  | ⟨2, _⟩, x => xor (x ⟨2, by omega⟩ && x ⟨4, by omega⟩) (x ⟨3, by omega⟩ && x ⟨6, by omega⟩)
  | ⟨3, _⟩, x => xor (x ⟨2, by omega⟩ && x ⟨5, by omega⟩) (x ⟨3, by omega⟩ && x ⟨7, by omega⟩)

/-- Exact `QuadPoly 8` representation of each output of `mm2x2Spec`. -/
def mm2x2Quad (r : Fin 4) : QuadPoly 8 where
  const := false
  lin := fun _ => false
  quad := fun i j =>
    match r.val with
    | 0 => (i.val == 0 && j.val == 4) || (i.val == 1 && j.val == 6)
    | 1 => (i.val == 0 && j.val == 5) || (i.val == 1 && j.val == 7)
    | 2 => (i.val == 2 && j.val == 4) || (i.val == 3 && j.val == 6)
    | _ => (i.val == 2 && j.val == 5) || (i.val == 3 && j.val == 7)

/-- Constructive tuple builders avoiding deep linear `Fin (2^n)` recursion inside `decide`. -/
def vec8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : BitString 8 := fun i =>
  match i.val with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7

theorem vec8_eta (x : BitString 8) :
    vec8 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
         (x ⟨4, by omega⟩) (x ⟨5, by omega⟩) (x ⟨6, by omega⟩) (x ⟨7, by omega⟩) = x := by
  funext ⟨i, hi⟩
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl

def vec7 (b0 b1 b2 b3 b4 b5 b6 : Bool) : BitString 7 := fun i =>
  match i.val with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6

theorem vec7_eta (x : BitString 7) :
    vec7 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
         (x ⟨4, by omega⟩) (x ⟨5, by omega⟩) (x ⟨6, by omega⟩) = x := by
  funext ⟨i, hi⟩
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl

def vec6 (b0 b1 b2 b3 b4 b5 : Bool) : BitString 6 := fun i =>
  match i.val with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5

theorem vec6_eta (x : BitString 6) :
    vec6 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
         (x ⟨3, by omega⟩) (x ⟨4, by omega⟩) (x ⟨5, by omega⟩) = x := by
  funext ⟨i, hi⟩
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl

theorem mm2x2Spec_eq_evalQuad (r : Fin 4) (x : BitString 8) :
    mm2x2Spec r x = evalQuad (mm2x2Quad r) x := by
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp [mm2x2Spec, evalQuad, mm2x2Quad, xorSum]
    generalize x 0 = x0; generalize x 1 = x1; generalize x 2 = x2; generalize x 3 = x3
    generalize x 4 = x4; generalize x 5 = x5; generalize x 6 = x6; generalize x 7 = x7
    revert x0 x1 x2 x3 x4 x5 x6 x7; decide

theorem mm2x2Spec_isQuad (r : Fin 4) : IsQuad (mm2x2Spec r) :=
  ⟨mm2x2Quad r, mm2x2Spec_eq_evalQuad r⟩

/-- Fast closed-form evaluation for any depth-1 (bilinear/quadratic) `BoolCircuit`. -/
theorem depth1_evalCircuit {n m k : Nat} (C : BoolCircuit n m k)
    (hprevL : ∀ j p, (C.gates j).lPrev p = false)
    (hprevR : ∀ j p, (C.gates j).rPrev p = false)
    (x : BitString n) (r : Fin m) :
    evalCircuit C x r =
      xor (C.outputs r).oConst
        (xor (xorSum n (fun i => (C.outputs r).oIn i && x i))
             (xorSum k (fun j => (C.outputs r).oGate j &&
               (xor (C.gates j).lConst (xorSum n (fun i => (C.gates j).lIn i && x i)) &&
                xor (C.gates j).rConst (xorSum n (fun i => (C.gates j).rIn i && x i)))))) := by
  unfold evalCircuit
  dsimp only
  congr 1
  congr 1
  apply xorSum_congr; intro j
  congr 1
  rw [evalGates_eq]
  unfold evalGateLhs evalGateRhs
  dsimp only
  have hL : xorSum j.val (fun p => (C.gates j).lPrev p && evalGates C x ⟨p.val, Nat.lt_trans p.isLt j.isLt⟩) = false := by
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero j.val)
    intro p; rw [hprevL j p]; rfl
  have hR : xorSum j.val (fun p => (C.gates j).rPrev p && evalGates C x ⟨p.val, Nat.lt_trans p.isLt j.isLt⟩) = false := by
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero j.val)
    intro p; rw [hprevR j p]; rfl
  rw [hL, hR, bool_xor_false, bool_xor_false]

/-- Explicit Strassen 7-AND depth-1 `BoolCircuit 8 4 7` witness for `mm2x2Spec`. -/
def strassenCircuit : BoolCircuit 8 4 7 where
  gates := fun j =>
    let masks : Nat × Nat := match j.val with
      | 0 => (9, 144)   -- (A00 ^ A11) & (B00 ^ B11)
      | 1 => (12, 16)   -- (A10 ^ A11) & B00
      | 2 => (1, 160)   -- A00 & (B01 ^ B11)
      | 3 => (8, 80)    -- A11 & (B10 ^ B00)
      | 4 => (3, 128)   -- (A00 ^ A01) & B11
      | 5 => (5, 48)    -- (A10 ^ A00) & (B00 ^ B01)
      | _ => (10, 192)  -- (A01 ^ A11) & (B10 ^ B11)
    { lConst := false
      lIn := fun i => bitAt masks.1 i.val
      lPrev := fun _ => false
      rConst := false
      rIn := fun i => bitAt masks.2 i.val
      rPrev := fun _ => false }
  outputs := fun r =>
    let oMask : Nat := match r.val with
      | 0 => 89  -- M0 ^ M3 ^ M4 ^ M6
      | 1 => 20  -- M2 ^ M4
      | 2 => 10  -- M1 ^ M3
      | _ => 39  -- M0 ^ M1 ^ M2 ^ M5
    { oConst := false
      oIn := fun _ => false
      oGate := fun j => bitAt oMask j.val }

theorem strassenCircuit_computes : Computes strassenCircuit mm2x2Spec := by
  intro x ⟨r, hr⟩
  rw [depth1_evalCircuit strassenCircuit (fun _ _ => rfl) (fun _ _ => rfl)]
  match r with
  | 0 | 1 | 2 | 3 =>
    simp only [strassenCircuit, mm2x2Spec, xorSum, bitAt, bool_false_xor, bool_xor_false,
               bool_false_and]
    generalize x ⟨0, by omega⟩ = a0; generalize x ⟨1, by omega⟩ = a1
    generalize x ⟨2, by omega⟩ = a2; generalize x ⟨3, by omega⟩ = a3
    generalize x ⟨4, by omega⟩ = b0; generalize x ⟨5, by omega⟩ = b1
    generalize x ⟨6, by omega⟩ = b2; generalize x ⟨7, by omega⟩ = b3
    revert a0 a1 a2 a3 b0 b1 b2 b3; decide

/-- Upper bound: Strassen's 7-AND circuit computes `2 × 2` binary matrix multiplication. -/
theorem mm2x2_mc_le_7 : HasMC mm2x2Spec 7 :=
  ⟨strassenCircuit, strassenCircuit_computes⟩

/-- Restricted `MM_2x2` along the hyperplane `L · x = b` (`7` remaining variables). -/
def restrictMM2x2 (L : Nat) (b : Bool) : Fin 4 → BitString 7 → Bool :=
  fun r y => mm2x2Spec r (evalAffine (hyperplaneMap 7 L b) y)

/-- Helper connecting a materialized `Alt7` quadruple to `restrictMM2x2 rep false`. -/
theorem restrictMM2x2_quad_of_alt7 (rep : Nat) (q0 q1 q2 q3 : Alt7)
    (hmatch : ∀ (r : Fin 4) (a b : Fin 7),
      restrictAltMat 7 (altMat (mm2x2Quad r)) rep a b =
      alt7ToMat (match r.val with | 0 => q0 | 1 => q1 | 2 => q2 | _ => q3) a b) :
    ∀ r : Fin 4, ∃ Q7 : QuadPoly 7,
      (∀ y, restrictMM2x2 rep false r y = evalQuad Q7 y) ∧
      altMat Q7 = alt7ToMat (match r.val with | 0 => q0 | 1 => q1 | 2 => q2 | _ => q3) := by
  intro r
  obtain ⟨Q7, hQ7_ev, hQ7_alt⟩ := altMat_hyperplaneMap (n := 7) (L := rep) false (mm2x2Quad r)
  refine ⟨Q7, fun y => (mm2x2Spec_eq_evalQuad r _).trans (hQ7_ev y), ?_⟩
  rw [hQ7_alt]
  funext a b
  exact hmatch r a b

/-! ## Section 4: Exact Multiplicative Complexity of `2 × 3` Minors (`MC(minors_2x3) = 5`) -/

/-- Exact specification of the three `2 × 2` minors of a `2 × 3` binary matrix
    `(m00, m01, m02; m10, m11, m12)` indexed `0..5`. -/
def minors2x3Spec : Fin 3 → BitString 6 → Bool
  | ⟨0, _⟩, x => xor (x ⟨0, by omega⟩ && x ⟨4, by omega⟩) (x ⟨1, by omega⟩ && x ⟨3, by omega⟩)
  | ⟨1, _⟩, x => xor (x ⟨0, by omega⟩ && x ⟨5, by omega⟩) (x ⟨2, by omega⟩ && x ⟨3, by omega⟩)
  | ⟨2, _⟩, x => xor (x ⟨1, by omega⟩ && x ⟨5, by omega⟩) (x ⟨2, by omega⟩ && x ⟨4, by omega⟩)

/-- Explicit 5-AND depth-1 `BoolCircuit 6 3 5` witness computing `minors2x3Spec`. -/
def minors2x3Circuit : BoolCircuit 6 3 5 where
  gates := fun j =>
    let masks : Nat × Nat := match j.val with
      | 0 => (4, 56)  -- m02 & (m10 ^ m11 ^ m12)
      | 1 => (2, 8)   -- m01 & m10
      | 2 => (1, 16)  -- m00 & m11
      | 3 => (5, 48)  -- (m00 ^ m02) & (m11 ^ m12)
      | _ => (7, 32)  -- (m00 ^ m01 ^ m02) & m12
    { lConst := false
      lIn := fun i => bitAt masks.1 i.val
      lPrev := fun _ => false
      rConst := false
      rIn := fun i => bitAt masks.2 i.val
      rPrev := fun _ => false }
  outputs := fun r =>
    let oMask : Nat := match r.val with
      | 0 => 6   -- p1 ^ p2
      | 1 => 13  -- p0 ^ p2 ^ p3
      | _ => 28  -- p2 ^ p3 ^ p4
    { oConst := false
      oIn := fun _ => false
      oGate := fun j => bitAt oMask j.val }

theorem minors_2x3_mc_le_5 : HasMC minors2x3Spec 5 := by
  refine ⟨minors2x3Circuit, fun x ⟨r, hr⟩ => ?_⟩
  rw [depth1_evalCircuit minors2x3Circuit (fun _ _ => rfl) (fun _ _ => rfl)]
  match r with
  | 0 | 1 | 2 =>
    simp only [minors2x3Circuit, minors2x3Spec, xorSum, bitAt, bool_false_xor, bool_xor_false,
               bool_false_and]
    generalize x ⟨0, by omega⟩ = m0; generalize x ⟨1, by omega⟩ = m1
    generalize x ⟨2, by omega⟩ = m2; generalize x ⟨3, by omega⟩ = m3
    generalize x ⟨4, by omega⟩ = m4; generalize x ⟨5, by omega⟩ = m5
    revert m0 m1 m2 m3 m4 m5; decide

/-- Retained outputs `(P01, P10, P11)` of Orbit 3 (`rep = 18`) restricted further along `L2 = 33`. -/
def orbit3MinorsSlice : Fin 3 → BitString 6 → Bool :=
  fun r z => restrictMM2x2 18 false ⟨r.val + 1, by omega⟩ (evalAffine (hyperplaneMap 6 33 false) z)

def orb3MinQ0 : Alt6 := ⟨false, false, false, true, false, false, false, false, true, false, false, false, false, false, false⟩
def orb3MinQ1 : Alt6 := ⟨false, false, true, false, false, true, false, false, false, false, false, false, false, false, false⟩
def orb3MinQ2 : Alt6 := ⟨false, false, false, false, false, false, false, false, false, false, true, false, false, true, false⟩

theorem orb3MinQ_match :
    ∀ (r : Fin 3) (a b : Fin 6),
      restrictAltMat 6 (restrictAltMat 7 (altMat (mm2x2Quad ⟨r.val + 1, by omega⟩)) 18) 33 a b =
      alt6ToMat (match r.val with | 0 => orb3MinQ0 | 1 => orb3MinQ1 | _ => orb3MinQ2) a b := by
  decide

theorem orbit3MinorsSlice_quad :
    ∀ r : Fin 3, ∃ Q6 : QuadPoly 6,
      (∀ z, orbit3MinorsSlice r z = evalQuad Q6 z) ∧
      altMat Q6 = alt6ToMat (match r.val with | 0 => orb3MinQ0 | 1 => orb3MinQ1 | _ => orb3MinQ2) := by
  intro r
  obtain ⟨Q7, hQ7_ev, hQ7_alt⟩ := altMat_hyperplaneMap (n := 7) (L := 18) false (mm2x2Quad ⟨r.val + 1, by omega⟩)
  obtain ⟨Q6, hQ6_ev, hQ6_alt⟩ := altMat_hyperplaneMap (n := 6) (L := 33) false Q7
  refine ⟨Q6, fun z => (mm2x2Spec_eq_evalQuad ⟨r.val + 1, by omega⟩ _).trans ((hQ7_ev _).trans (hQ6_ev z)), ?_⟩
  rw [hQ6_alt, hQ7_alt]
  funext a b
  exact orb3MinQ_match r a b

/-- Kernel-checked verification of all `63/63` Orbit-3 `2 × 3` minors `L3` rigidity certificates
    (`252` `4 × 4` Pfaffian proofs). -/
theorem orbit3L3_certs_verified :
    checkTreeL3 orb3MinQ0 orb3MinQ1 orb3MinQ2 (fun L => L == 0) 6 0 orbit3L3Tree = true := by
  rfl

theorem orbit3MinorsSlice_mc_ge_5 : ¬ HasMC orbit3MinorsSlice 4 := by
  intro hMC
  have hall := checkTreeL3_sound orb3MinQ0 orb3MinQ1 orb3MinQ2 orbit3MinorsSlice_quad
    (fun L => L == 0) orbit3L3Tree orbit3L3_certs_verified
  rcases mc_first_gate_hyperplane_elim hMC with h3 | ⟨u, v, hu, _, _, helim⟩
  · have h1 := mc_input_affine_pullback (hyperplaneMap 5 1 false) h3
    exact hall ⟨1, by omega⟩ rfl h1
  · let L3 : Fin 64 := encodeBits u
    have hL3_ne : L3.val ≠ 0 := by
      intro hz
      apply hu
      funext i
      rw [← bitAt_encodeBits u i, show (encodeBits u).val = 0 from hz]
      simp [bitAt]
    have hdot : ∀ y : BitString 5,
        xorSum 6 (fun i => u i && evalAffine (hyperplaneMap 5 L3.val false) y i) = false := by
      intro y
      have hcongr : xorSum 6 (fun i => u i && evalAffine (hyperplaneMap 5 L3.val false) y i) =
          xorSum 6 (fun i => bitAt L3.val i.val && evalAffine (hyperplaneMap 5 L3.val false) y i) := by
        apply xorSum_congr; intro i; rw [bitAt_encodeBits u i]
      rw [hcongr]
      exact hyperplaneMap_dot_eq (by omega) L3.isLt false y
    have hsub := helim 5 (hyperplaneMap 5 L3.val false) false (Or.inl hdot)
    have hdis : (L3.val == 0) = false := by
      cases h : (L3.val == 0)
      · rfl
      · exfalso; exact hL3_ne (eq_of_beq h)
    exact hall L3 hdis hsub

/-- Coordinate permutation mapping `orbit3MinorsSlice` inputs `(A00, A01, A10, A11, B01, B11)`
    to `minors2x3Spec` inputs `(m00, m01, m02, m10, m11, m12)`. -/
def minorsFromOrbit3Map : AffineMap 6 6 where
  c := fun _ => false
  M := fun i j =>
    match i.val with
    | 0 => decide (j.val = 0)
    | 1 => decide (j.val = 2)
    | 2 => decide (j.val = 5)
    | 3 => decide (j.val = 1)
    | 4 => decide (j.val = 3)
    | _ => decide (j.val = 4)

def minorsSwapOutMat : F2Matrix 3 3 := fun r' r =>
  match r'.val, r.val with
  | 0, 1 => true
  | 1, 0 => true
  | 2, 2 => true
  | _, _ => false

theorem orbit3MinorsSlice_eq_minors2x3_dec :
    ∀ (k : Fin 64) (r : Fin 3),
      orbit3MinorsSlice r (decodeBits k) =
      xorSum 3 (fun q => minorsSwapOutMat r q && minors2x3Spec q (evalAffine minorsFromOrbit3Map (decodeBits k))) := by
  decide

/-- Lower bound: NO arbitrary-depth 4-AND Boolean circuit can compute the three `2 × 2` minors
    of a `2 × 3` binary matrix (`MC(minors_2x3) ≥ 5`). -/
theorem minors_2x3_mc_ge_5 : ¬ HasMC minors2x3Spec 4 := by
  intro hMC
  have h1 := mc_input_affine_pullback minorsFromOrbit3Map hMC
  have h2 := mc_output_linear_map minorsSwapOutMat h1
  have heq : (fun r z => xorSum 3 (fun q => minorsSwapOutMat r q &&
      minors2x3Spec q (evalAffine minorsFromOrbit3Map z))) = orbit3MinorsSlice := by
    funext r z
    have h := (orbit3MinorsSlice_eq_minors2x3_dec (encodeBits z) r).symm
    rwa [decodeBits_encodeBits] at h
  rw [heq] at h2
  exact orbit3MinorsSlice_mc_ge_5 h2

/-- Exact arbitrary-depth multiplicative complexity of the three `2 × 2` minors of a `2 × 3` matrix. -/
theorem minors_2x3_mc_eq_5 : HasMC minors2x3Spec 5 ∧ ¬ HasMC minors2x3Spec 4 :=
  ⟨minors_2x3_mc_le_5, minors_2x3_mc_ge_5⟩

/-! ## Section 5: All Six Orbit Lower Bounds (`orbit0_mc_ge_6 .. orbit5_mc_ge_6`) -/

/-- Helper extracting distinct nonzero 7-bit masks `{mu, mv, muv}` from `mc_first_gate_hyperplane_elim`. -/
theorem encodeBits_nonzero {n : Nat} {u : BitString n} (hu : u ≠ fun _ => false) :
    (encodeBits u).val ≠ 0 := by
  intro hz
  apply hu
  funext i
  rw [← bitAt_encodeBits u i, hz]
  simp [bitAt]

theorem encodeBits_ne_of_ne {n : Nat} {u v : BitString n} (h : u ≠ v) :
    (encodeBits u).val ≠ (encodeBits v).val := by
  intro heq
  apply h
  have hf : encodeBits u = encodeBits v := Fin.ext heq
  rw [← decodeBits_encodeBits u, ← decodeBits_encodeBits v, hf]

theorem hyperplane_elim_to_mask7 {F : Fin 4 → BitString 7 → Bool}
    (u : BitString 7) (hu : u ≠ fun _ => false)
    (helim : ∀ (T : AffineMap 6 7),
      (∀ y : BitString 6, xorSum 7 (fun i => u i && evalAffine T y i) = false) →
      HasMC (fun r y => F r (evalAffine T y)) 4) :
    HasMC (fun r y => F r (evalAffine (hyperplaneMap 6 (encodeBits u).val false) y)) 4 := by
  apply helim (hyperplaneMap 6 (encodeBits u).val false)
  intro y
  have hcongr : xorSum 7 (fun i => u i && evalAffine (hyperplaneMap 6 (encodeBits u).val false) y i) =
      xorSum 7 (fun i => bitAt (encodeBits u).val i.val && evalAffine (hyperplaneMap 6 (encodeBits u).val false) y i) := by
    apply xorSum_congr; intro i; rw [bitAt_encodeBits u i]
  rw [hcongr]
  have hpos : 0 < (encodeBits u).val := Nat.pos_of_ne_zero (encodeBits_nonzero hu)
  exact hyperplaneMap_dot_eq hpos (encodeBits u).isLt false y

/-! ### Orbit 0 (`rep_0 = 1 = A00`, size 18): Double Nonlinear Variable Elimination -/

def orbit0Form : Fin 4 → BitString 7 → Bool
  | ⟨0, _⟩, y => y ⟨0, by omega⟩ && y ⟨5, by omega⟩
  | ⟨1, _⟩, y => y ⟨0, by omega⟩ && y ⟨6, by omega⟩
  | ⟨2, _⟩, y => xor (y ⟨1, by omega⟩ && y ⟨3, by omega⟩) (y ⟨2, by omega⟩ && y ⟨5, by omega⟩)
  | ⟨3, _⟩, y => xor (y ⟨1, by omega⟩ && y ⟨4, by omega⟩) (y ⟨2, by omega⟩ && y ⟨6, by omega⟩)

theorem restrictMM2x2_1_eq_dec :
    ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool) (r : Fin 4),
      restrictMM2x2 1 false r (vec7 b0 b1 b2 b3 b4 b5 b6) =
      orbit0Form r (vec7 b0 b1 b2 b3 b4 b5 b6) := by
  decide

theorem restrictMM2x2_1_eq : restrictMM2x2 1 false = orbit0Form := by
  funext r y
  have h := restrictMM2x2_1_eq_dec
    (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) (y ⟨2, by omega⟩) (y ⟨3, by omega⟩)
    (y ⟨4, by omega⟩) (y ⟨5, by omega⟩) (y ⟨6, by omega⟩) r
  rwa [vec7_eta] at h

def orbit0Reduced : Fin 4 → BitString 4 → Bool
  | ⟨0, _⟩, w => w ⟨0, by omega⟩ && w ⟨2, by omega⟩
  | ⟨1, _⟩, w => w ⟨0, by omega⟩ && w ⟨3, by omega⟩
  | ⟨2, _⟩, w => w ⟨1, by omega⟩ && w ⟨2, by omega⟩
  | ⟨3, _⟩, w => w ⟨1, by omega⟩ && w ⟨3, by omega⟩

def orbit0ReducedQuad (r : Fin 4) : QuadPoly 4 where
  const := false
  lin := fun _ => false
  quad := fun i j =>
    match r.val with
    | 0 => i.val == 0 && j.val == 2
    | 1 => i.val == 0 && j.val == 3
    | 2 => i.val == 1 && j.val == 2
    | _ => i.val == 1 && j.val == 3

theorem orbit0Reduced_eq_quad_dec :
    ∀ (k : Fin 16) (r : Fin 4), orbit0Reduced r (decodeBits k) = evalQuad (orbit0ReducedQuad r) (decodeBits k) := by
  decide

theorem orbit0Reduced_linIndep : LinIndepModAffine orbit0Reduced := by
  let pi : Fin 4 → Fin 4 := fun a => match a.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨0, by omega⟩ | 2 => ⟨1, by omega⟩ | _ => ⟨1, by omega⟩
  let qi : Fin 4 → Fin 4 := fun a => match a.val with | 0 => ⟨2, by omega⟩ | 1 => ⟨3, by omega⟩ | 2 => ⟨2, by omega⟩ | _ => ⟨3, by omega⟩
  let inv : F2Matrix 4 4 := fun i j => decide (i = j)
  apply linIndepModAffine_of_inv_submatrix (fun r => altMat (orbit0ReducedQuad r)) pi qi inv
  · decide
  · intro r
    refine ⟨orbit0ReducedQuad r, fun w => ?_, rfl⟩
    have h := orbit0Reduced_eq_quad_dec (encodeBits w) r
    rwa [decodeBits_encodeBits] at h

theorem orbit0_mc_ge_6 : ¬ HasMC (restrictMM2x2 1 false) 5 := by
  rw [restrictMM2x2_1_eq]
  intro hMC
  -- Step 1: Eliminate B00 (coord 3) via mc_nonlinear_var_elim
  have hnl1 : ∃ (r : Fin 4) (x y : BitString 7),
      xor (orbit0Form r (setCoord x ⟨3, by omega⟩ true)) (orbit0Form r (setCoord x ⟨3, by omega⟩ false)) ≠
      xor (orbit0Form r (setCoord y ⟨3, by omega⟩ true)) (orbit0Form r (setCoord y ⟨3, by omega⟩ false)) :=
    ⟨⟨2, by omega⟩, unitBit ⟨1, by omega⟩, zeroBit 7, by decide⟩
  obtain ⟨ψ1, _, hMC1⟩ := mc_nonlinear_var_elim ⟨3, by omega⟩ hMC hnl1
  -- Step 2: Eliminate B01 (coord 4) via mc_nonlinear_var_elim (output 3 does not depend on coord 3)
  have hnl2 : ∃ (r : Fin 4) (x y : BitString 7),
      xor (orbit0Form r (setCoord (setCoord x ⟨4, by omega⟩ true) ⟨3, by omega⟩ (ψ1 (setCoord x ⟨4, by omega⟩ true))))
          (orbit0Form r (setCoord (setCoord x ⟨4, by omega⟩ false) ⟨3, by omega⟩ (ψ1 (setCoord x ⟨4, by omega⟩ false)))) ≠
      xor (orbit0Form r (setCoord (setCoord y ⟨4, by omega⟩ true) ⟨3, by omega⟩ (ψ1 (setCoord y ⟨4, by omega⟩ true))))
          (orbit0Form r (setCoord (setCoord y ⟨4, by omega⟩ false) ⟨3, by omega⟩ (ψ1 (setCoord y ⟨4, by omega⟩ false)))) := by
    refine ⟨⟨3, by omega⟩, unitBit ⟨1, by omega⟩, zeroBit 7, ?_⟩
    simp [orbit0Form, setCoord, unitBit, zeroBit]
  obtain ⟨ψ2, _, hMC2⟩ := mc_nonlinear_var_elim ⟨4, by omega⟩ hMC1 hnl2
  -- Step 3: Set A10 = 0 (coord 1) to annihilate both ψ1 and ψ2
  let T0 : AffineMap 4 7 := {
    c := fun _ => false
    M := fun i j =>
      match i.val with
      | 0 => decide (j.val = 0)
      | 2 => decide (j.val = 1)
      | 5 => decide (j.val = 2)
      | 6 => decide (j.val = 3)
      | _ => false
  }
  have hMC3 := mc_input_affine_pullback T0 hMC2
  have hT0_eval : ∀ (w : BitString 4),
      evalAffine T0 w ⟨0, by omega⟩ = w ⟨0, by omega⟩ ∧
      evalAffine T0 w ⟨1, by omega⟩ = false ∧
      evalAffine T0 w ⟨2, by omega⟩ = w ⟨1, by omega⟩ ∧
      evalAffine T0 w ⟨5, by omega⟩ = w ⟨2, by omega⟩ ∧
      evalAffine T0 w ⟨6, by omega⟩ = w ⟨3, by omega⟩ := by
    intro w
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [evalAffine, T0, xorSum]
  have heq : (fun r w => orbit0Form r (setCoord (setCoord (evalAffine T0 w) ⟨4, by omega⟩ (ψ2 (evalAffine T0 w)))
      ⟨3, by omega⟩ (ψ1 (setCoord (evalAffine T0 w) ⟨4, by omega⟩ (ψ2 (evalAffine T0 w)))))) = orbit0Reduced := by
    funext ⟨r, hr⟩ w
    obtain ⟨h0, h1, h2, h5, h6⟩ := hT0_eval w
    let z1 := setCoord (evalAffine T0 w) ⟨4, by omega⟩ (ψ2 (evalAffine T0 w))
    let z2 := setCoord z1 ⟨3, by omega⟩ (ψ1 z1)
    have hz0 : z2 ⟨0, by omega⟩ = w ⟨0, by omega⟩ := by
      dsimp only [z2, z1]; rw [setCoord_ne _ _ _ _ (by intro e; cases e), setCoord_ne _ _ _ _ (by intro e; cases e), h0]
    have hz1 : z2 ⟨1, by omega⟩ = false := by
      dsimp only [z2, z1]; rw [setCoord_ne _ _ _ _ (by intro e; cases e), setCoord_ne _ _ _ _ (by intro e; cases e), h1]
    have hz2 : z2 ⟨2, by omega⟩ = w ⟨1, by omega⟩ := by
      dsimp only [z2, z1]; rw [setCoord_ne _ _ _ _ (by intro e; cases e), setCoord_ne _ _ _ _ (by intro e; cases e), h2]
    have hz5 : z2 ⟨5, by omega⟩ = w ⟨2, by omega⟩ := by
      dsimp only [z2, z1]; rw [setCoord_ne _ _ _ _ (by intro e; cases e), setCoord_ne _ _ _ _ (by intro e; cases e), h5]
    have hz6 : z2 ⟨6, by omega⟩ = w ⟨3, by omega⟩ := by
      dsimp only [z2, z1]; rw [setCoord_ne _ _ _ _ (by intro e; cases e), setCoord_ne _ _ _ _ (by intro e; cases e), h6]
    match r with
    | 0 => change (z2 ⟨0, by omega⟩ && z2 ⟨5, by omega⟩) = _; rw [hz0, hz5]; rfl
    | 1 => change (z2 ⟨0, by omega⟩ && z2 ⟨6, by omega⟩) = _; rw [hz0, hz6]; rfl
    | 2 => change xor (z2 ⟨1, by omega⟩ && z2 ⟨3, by omega⟩) (z2 ⟨2, by omega⟩ && z2 ⟨5, by omega⟩) = _; rw [hz1, hz2, hz5]; simp [orbit0Reduced]
    | 3 => change xor (z2 ⟨1, by omega⟩ && z2 ⟨4, by omega⟩) (z2 ⟨2, by omega⟩ && z2 ⟨6, by omega⟩) = _; rw [hz1, hz2, hz6]; simp [orbit0Reduced]
  rw [heq] at hMC3
  exact mc_ge_of_linIndepModAffine orbit0Reduced_linIndep hMC3

/-! ### Orbit 1 (`rep_1 = 6 = A01 ⊕ A10`, size 12): 124/127 Rigid, Zero Surviving 2-Flats -/

def orb1Q0 : Alt7 := ⟨false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false⟩
def orb1Q1 : Alt7 := ⟨false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩
def orb1Q2 : Alt7 := ⟨false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false⟩
def orb1Q3 : Alt7 := ⟨false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false⟩

theorem orb1Q_match :
    ∀ (r : Fin 4) (a b : Fin 7),
      restrictAltMat 7 (altMat (mm2x2Quad r)) 6 a b =
      alt7ToMat (match r.val with | 0 => orb1Q0 | 1 => orb1Q1 | 2 => orb1Q2 | _ => orb1Q3) a b := by
  decide

def orbit1AllowNone (L : Nat) : Bool := L == 0 || L == 2 || L == 3 || L == 6

theorem orbit1L2_certs_verified :
    checkTreeL2 orb1Q0 orb1Q1 orb1Q2 orb1Q3 orbit1AllowNone 7 0 orbit1L2Tree = true := by
  rfl

def orbit1SurvVal : Ix3 → Nat | .i0 => 2 | .i1 => 3 | .i2 => 6

theorem orbit1_no_2flat_ix (a b : Ix3) (hab : a ≠ b) :
    let u := orbit1SurvVal a
    let v := orbit1SurvVal b
    let w := encodeBits (fun i : Fin 7 => xor (bitAt u i.val) (bitAt v i.val))
    orbit1AllowNone w.val = false := by
  cases a <;> cases b <;> first | exact absurd rfl hab | decide

theorem orbit1_no_2flat (u v : Fin 128)
    (hu : u.val = 2 ∨ u.val = 3 ∨ u.val = 6)
    (hv : v.val = 2 ∨ v.val = 3 ∨ v.val = 6)
    (hne : u ≠ v) :
    let w := encodeBits (fun i : Fin 7 => xor (bitAt u.val i.val) (bitAt v.val i.val))
    orbit1AllowNone w.val = false := by
  have hu' : ∃ a : Ix3, u.val = orbit1SurvVal a := by
    rcases hu with h | h | h
    · exact ⟨.i0, h⟩
    · exact ⟨.i1, h⟩
    · exact ⟨.i2, h⟩
  have hv' : ∃ b : Ix3, v.val = orbit1SurvVal b := by
    rcases hv with h | h | h
    · exact ⟨.i0, h⟩
    · exact ⟨.i1, h⟩
    · exact ⟨.i2, h⟩
  obtain ⟨a, ha⟩ := hu'
  obtain ⟨b, hb⟩ := hv'
  have hab : a ≠ b := by
    intro e; subst e; apply hne; apply Fin.ext; rw [ha, hb]
  have hres := orbit1_no_2flat_ix a b hab
  simpa only [ha, hb] using hres

theorem orbit1_mc_ge_6 : ¬ HasMC (restrictMM2x2 6 false) 5 := by
  intro hMC
  have hQ := restrictMM2x2_quad_of_alt7 6 orb1Q0 orb1Q1 orb1Q2 orb1Q3 orb1Q_match
  have hall := checkTreeL2_sound orb1Q0 orb1Q1 orb1Q2 orb1Q3 hQ orbit1AllowNone orbit1L2Tree orbit1L2_certs_verified
  rcases mc_first_gate_hyperplane_elim hMC with h4 | ⟨u, v, hu, hv, huv, helim⟩
  · exact hall ⟨1, by omega⟩ rfl (mc_input_affine_pullback (hyperplaneMap 6 1 false) h4)
  · have hmu := hyperplane_elim_to_mask7 u hu (fun T hT => helim 6 T false (Or.inl hT))
    have hmv := hyperplane_elim_to_mask7 v hv (fun T hT => helim 6 T false (Or.inr (Or.inl hT)))
    have huv_ne : (fun i => xor (u i) (v i)) ≠ (fun _ => false) := by
      intro heq; apply huv; funext i
      have hi := congrFun heq i
      cases hu' : u i <;> cases hv' : v i <;> simp [hu', hv'] at hi ⊢
    have hmuv := hyperplane_elim_to_mask7 (fun i => xor (u i) (v i)) huv_ne
      (fun T hT => helim 6 T false (Or.inr (Or.inr hT)))
    have hu_in : (encodeBits u).val = 2 ∨ (encodeBits u).val = 3 ∨ (encodeBits u).val = 6 := by
      cases h : orbit1AllowNone (encodeBits u).val
      · exact False.elim (hall (encodeBits u) h hmu)
      · have hne0 := encodeBits_nonzero hu
        unfold orbit1AllowNone at h
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        omega
    have hv_in : (encodeBits v).val = 2 ∨ (encodeBits v).val = 3 ∨ (encodeBits v).val = 6 := by
      cases h : orbit1AllowNone (encodeBits v).val
      · exact False.elim (hall (encodeBits v) h hmv)
      · have hne0 := encodeBits_nonzero hv
        unfold orbit1AllowNone at h
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        omega
    have hne_uv : encodeBits u ≠ encodeBits v := fun e => encodeBits_ne_of_ne huv (congrArg Fin.val e)
    have hno := orbit1_no_2flat (encodeBits u) (encodeBits v) hu_in hv_in hne_uv
    have heq_w : encodeBits (fun i : Fin 7 => xor (bitAt (encodeBits u).val i.val) (bitAt (encodeBits v).val i.val)) =
        encodeBits (fun i => xor (u i) (v i)) := by
      congr 1; funext i; rw [bitAt_encodeBits u i, bitAt_encodeBits v i]
    rw [heq_w] at hno
    exact hall (encodeBits (fun i => xor (u i) (v i))) hno hmuv

/-! ### Orbit 2 (`rep_2 = 17 = A00 ⊕ B00`, size 54): 124/127 Rigid + Unique 2-Flat Killed at `L2 = 2` -/

def orb2Q0 : Alt7 := ⟨false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false⟩
def orb2Q1 : Alt7 := ⟨false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩
def orb2Q2 : Alt7 := ⟨false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false⟩
def orb2Q3 : Alt7 := ⟨false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false⟩

theorem orb2Q_match :
    ∀ (r : Fin 4) (a b : Fin 7),
      restrictAltMat 7 (altMat (mm2x2Quad r)) 17 a b =
      alt7ToMat (match r.val with | 0 => orb2Q0 | 1 => orb2Q1 | 2 => orb2Q2 | _ => orb2Q3) a b := by
  decide

def orbit2AllowNone (L : Nat) : Bool := L == 0 || L == 2 || L == 32 || L == 34

theorem orbit2L2_certs_verified :
    checkTreeL2 orb2Q0 orb2Q1 orb2Q2 orb2Q3 orbit2AllowNone 7 0 orbit2L2Tree = true := by
  rfl

/-- Explicit form of Orbit 2 restricted further along `L2 = 2` (`A01 = 0`, 6 variables `A00,A10,A11,B01,B10,B11`). -/
def orbit2L2Form : Fin 4 → BitString 6 → Bool
  | ⟨0, _⟩, z => z ⟨0, by omega⟩
  | ⟨1, _⟩, z => z ⟨0, by omega⟩ && z ⟨3, by omega⟩
  | ⟨2, _⟩, z => xor (z ⟨0, by omega⟩ && z ⟨1, by omega⟩) (z ⟨2, by omega⟩ && z ⟨4, by omega⟩)
  | ⟨3, _⟩, z => xor (z ⟨1, by omega⟩ && z ⟨3, by omega⟩) (z ⟨2, by omega⟩ && z ⟨5, by omega⟩)

theorem restrictOrbit2_2_eq_dec :
    ∀ (k : Fin 64) (r : Fin 4),
      restrictMM2x2 17 false r (evalAffine (hyperplaneMap 6 2 false) (decodeBits k)) =
      orbit2L2Form r (decodeBits k) := by
  decide

theorem restrictOrbit2_2_eq :
    (fun r z => restrictMM2x2 17 false r (evalAffine (hyperplaneMap 6 2 false) z)) = orbit2L2Form := by
  funext r z
  have h := restrictOrbit2_2_eq_dec (encodeBits z) r
  rwa [decodeBits_encodeBits] at h

def orbit2Reduced : Fin 3 → BitString 3 → Bool
  | ⟨0, _⟩, w => w ⟨0, by omega⟩ && w ⟨2, by omega⟩
  | ⟨1, _⟩, w => w ⟨0, by omega⟩ && w ⟨1, by omega⟩
  | ⟨2, _⟩, w => w ⟨1, by omega⟩ && w ⟨2, by omega⟩

def orbit2ReducedQuad (r : Fin 3) : QuadPoly 3 where
  const := false
  lin := fun _ => false
  quad := fun i j =>
    match r.val with
    | 0 => i.val == 0 && j.val == 2
    | 1 => i.val == 0 && j.val == 1
    | _ => i.val == 1 && j.val == 2

theorem orbit2Reduced_eq_quad_dec :
    ∀ (k : Fin 8) (r : Fin 3), orbit2Reduced r (decodeBits k) = evalQuad (orbit2ReducedQuad r) (decodeBits k) := by
  decide

theorem orbit2Reduced_linIndep : LinIndepModAffine orbit2Reduced := by
  let pi : Fin 3 → Fin 3 := fun a => match a.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨0, by omega⟩ | _ => ⟨1, by omega⟩
  let qi : Fin 3 → Fin 3 := fun a => match a.val with | 0 => ⟨2, by omega⟩ | 1 => ⟨1, by omega⟩ | _ => ⟨2, by omega⟩
  let inv : F2Matrix 3 3 := fun i j => decide (i = j)
  apply linIndepModAffine_of_inv_submatrix (fun r => altMat (orbit2ReducedQuad r)) pi qi inv
  · decide
  · intro r
    refine ⟨orbit2ReducedQuad r, fun w => ?_, rfl⟩
    have h := orbit2Reduced_eq_quad_dec (encodeBits w) r
    rwa [decodeBits_encodeBits] at h

theorem orbit2_L2_2_mc_ge_5 :
    ¬ HasMC (fun r z => restrictMM2x2 17 false r (evalAffine (hyperplaneMap 6 2 false) z)) 4 := by
  rw [restrictOrbit2_2_eq]
  intro hMC
  -- Step 1: Eliminate B10 (coord 4) via mc_nonlinear_var_elim
  have hnl1 : ∃ (r : Fin 4) (x y : BitString 6),
      xor (orbit2L2Form r (setCoord x ⟨4, by omega⟩ true)) (orbit2L2Form r (setCoord x ⟨4, by omega⟩ false)) ≠
      xor (orbit2L2Form r (setCoord y ⟨4, by omega⟩ true)) (orbit2L2Form r (setCoord y ⟨4, by omega⟩ false)) :=
    ⟨⟨2, by omega⟩, unitBit ⟨2, by omega⟩, zeroBit 6, by decide⟩
  obtain ⟨ψ1, _, hMC1⟩ := mc_nonlinear_var_elim ⟨4, by omega⟩ hMC hnl1
  -- Step 2: Eliminate B11 (coord 5) via mc_nonlinear_var_elim (output 3 does not depend on coord 4)
  have hnl2 : ∃ (r : Fin 4) (x y : BitString 6),
      xor (orbit2L2Form r (setCoord (setCoord x ⟨5, by omega⟩ true) ⟨4, by omega⟩ (ψ1 (setCoord x ⟨5, by omega⟩ true))))
          (orbit2L2Form r (setCoord (setCoord x ⟨5, by omega⟩ false) ⟨4, by omega⟩ (ψ1 (setCoord x ⟨5, by omega⟩ false)))) ≠
      xor (orbit2L2Form r (setCoord (setCoord y ⟨5, by omega⟩ true) ⟨4, by omega⟩ (ψ1 (setCoord y ⟨5, by omega⟩ true))))
          (orbit2L2Form r (setCoord (setCoord y ⟨5, by omega⟩ false) ⟨4, by omega⟩ (ψ1 (setCoord y ⟨5, by omega⟩ false)))) := by
    refine ⟨⟨3, by omega⟩, unitBit ⟨2, by omega⟩, zeroBit 6, ?_⟩
    simp [orbit2L2Form, setCoord, unitBit, zeroBit]
  obtain ⟨ψ2, _, hMC2⟩ := mc_nonlinear_var_elim ⟨5, by omega⟩ hMC1 hnl2
  -- Step 3: Set A11 = 0 (coord 2) to annihilate ψ1, ψ2, and project onto outputs (1, 2, 3)
  let T2 : AffineMap 3 6 := {
    c := fun _ => false
    M := fun i j =>
      match i.val with
      | 0 => decide (j.val = 0)
      | 1 => decide (j.val = 1)
      | 3 => decide (j.val = 2)
      | _ => false
  }
  let proj3 : F2Matrix 3 4 := fun r' r =>
    match r'.val, r.val with
    | 0, 1 => true | 1, 2 => true | 2, 3 => true | _, _ => false
  have hMC3 := mc_output_linear_map proj3 (mc_input_affine_pullback T2 hMC2)
  have hT2_eval : ∀ w : BitString 3,
      evalAffine T2 w ⟨0, by omega⟩ = w ⟨0, by omega⟩ ∧
      evalAffine T2 w ⟨1, by omega⟩ = w ⟨1, by omega⟩ ∧
      evalAffine T2 w ⟨2, by omega⟩ = false ∧
      evalAffine T2 w ⟨3, by omega⟩ = w ⟨2, by omega⟩ := by
    intro w
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [evalAffine, T2, xorSum]
  have heq : (fun r' w => xorSum 4 (fun r => proj3 r' r &&
      orbit2L2Form r (setCoord (setCoord (evalAffine T2 w) ⟨5, by omega⟩ (ψ2 (evalAffine T2 w)))
        ⟨4, by omega⟩ (ψ1 (setCoord (evalAffine T2 w) ⟨5, by omega⟩ (ψ2 (evalAffine T2 w))))))) =
      orbit2Reduced := by
    funext ⟨r', hr'⟩ w
    obtain ⟨h0, h1, h2, h3⟩ := hT2_eval w
    let z1 := setCoord (evalAffine T2 w) ⟨5, by omega⟩ (ψ2 (evalAffine T2 w))
    let z2 := setCoord z1 ⟨4, by omega⟩ (ψ1 z1)
    have hz0 : z2 ⟨0, by omega⟩ = w ⟨0, by omega⟩ := by
      dsimp only [z2, z1]; rw [setCoord_ne _ _ _ _ (by intro e; cases e), setCoord_ne _ _ _ _ (by intro e; cases e), h0]
    have hz1 : z2 ⟨1, by omega⟩ = w ⟨1, by omega⟩ := by
      dsimp only [z2, z1]; rw [setCoord_ne _ _ _ _ (by intro e; cases e), setCoord_ne _ _ _ _ (by intro e; cases e), h1]
    have hz2 : z2 ⟨2, by omega⟩ = false := by
      dsimp only [z2, z1]; rw [setCoord_ne _ _ _ _ (by intro e; cases e), setCoord_ne _ _ _ _ (by intro e; cases e), h2]
    have hz3 : z2 ⟨3, by omega⟩ = w ⟨2, by omega⟩ := by
      dsimp only [z2, z1]; rw [setCoord_ne _ _ _ _ (by intro e; cases e), setCoord_ne _ _ _ _ (by intro e; cases e), h3]
    match r' with
    | 0 =>
      simp only [xorSum, proj3, bool_false_and, bool_true_and, bool_false_xor, bool_xor_false]
      change (z2 ⟨0, by omega⟩ && z2 ⟨3, by omega⟩) = _
      rw [hz0, hz3]; rfl
    | 1 =>
      simp only [xorSum, proj3, bool_false_and, bool_true_and, bool_false_xor, bool_xor_false]
      change xor (z2 ⟨0, by omega⟩ && z2 ⟨1, by omega⟩) (z2 ⟨2, by omega⟩ && z2 ⟨4, by omega⟩) = _
      rw [hz0, hz1, hz2]; simp [orbit2Reduced]
    | 2 =>
      simp only [xorSum, proj3, bool_false_and, bool_true_and, bool_false_xor, bool_xor_false]
      change xor (z2 ⟨1, by omega⟩ && z2 ⟨3, by omega⟩) (z2 ⟨2, by omega⟩ && z2 ⟨5, by omega⟩) = _
      rw [hz1, hz2, hz3]; simp [orbit2Reduced]
  rw [heq] at hMC3
  exact mc_ge_of_linIndepModAffine orbit2Reduced_linIndep hMC3

theorem orbit2_mc_ge_6 : ¬ HasMC (restrictMM2x2 17 false) 5 := by
  intro hMC
  have hQ := restrictMM2x2_quad_of_alt7 17 orb2Q0 orb2Q1 orb2Q2 orb2Q3 orb2Q_match
  have hall := checkTreeL2_sound orb2Q0 orb2Q1 orb2Q2 orb2Q3 hQ orbit2AllowNone orbit2L2Tree orbit2L2_certs_verified
  rcases mc_first_gate_hyperplane_elim hMC with h4 | ⟨u, v, hu, hv, huv, helim⟩
  · exact hall ⟨1, by omega⟩ rfl (mc_input_affine_pullback (hyperplaneMap 6 1 false) h4)
  · have hmu := hyperplane_elim_to_mask7 u hu (fun T hT => helim 6 T false (Or.inl hT))
    have hmv := hyperplane_elim_to_mask7 v hv (fun T hT => helim 6 T false (Or.inr (Or.inl hT)))
    let uv : BitString 7 := fun i => xor (u i) (v i)
    have huv_ne : uv ≠ (fun _ => false) := by
      intro heq; apply huv; funext i
      have hi := congrFun heq i
      cases hu' : u i <;> cases hv' : v i <;> simp [uv, hu', hv'] at hi ⊢
    have hmuv := hyperplane_elim_to_mask7 uv huv_ne (fun T hT => helim 6 T false (Or.inr (Or.inr hT)))
    have hin : ∀ (z : BitString 7), z ≠ (fun _ => false) →
        HasMC (fun r y => restrictMM2x2 17 false r (evalAffine (hyperplaneMap 6 (encodeBits z).val false) y)) 4 →
        (encodeBits z).val = 2 ∨ (encodeBits z).val = 32 ∨ (encodeBits z).val = 34 := by
      intro z hz hmz
      cases h : orbit2AllowNone (encodeBits z).val
      · exact False.elim (hall (encodeBits z) h hmz)
      · have hne0 := encodeBits_nonzero hz
        unfold orbit2AllowNone at h
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        omega
    have hu_in := hin u hu hmu
    have hv_in := hin v hv hmv
    have huv_in := hin uv huv_ne hmuv
    have hne1 : (encodeBits u).val ≠ (encodeBits v).val := encodeBits_ne_of_ne huv
    have hne2 : (encodeBits u).val ≠ (encodeBits uv).val := by
      apply encodeBits_ne_of_ne; intro heq; apply hv; funext i
      have hi := congrFun heq i; dsimp only [uv] at hi
      cases hu' : u i <;> cases hv' : v i <;> simp [hu', hv'] at hi ⊢
    have hne3 : (encodeBits v).val ≠ (encodeBits uv).val := by
      apply encodeBits_ne_of_ne; intro heq; apply hu; funext i
      have hi := congrFun heq i; dsimp only [uv] at hi
      cases hu' : u i <;> cases hv' : v i <;> simp [hu', hv'] at hi ⊢
    have hhas2 : (encodeBits u).val = 2 ∨ (encodeBits v).val = 2 ∨ (encodeBits uv).val = 2 := by omega
    rcases hhas2 with h2 | h2 | h2
    · rw [h2] at hmu; exact orbit2_L2_2_mc_ge_5 hmu
    · rw [h2] at hmv; exact orbit2_L2_2_mc_ge_5 hmv
    · rw [h2] at hmuv; exact orbit2_L2_2_mc_ge_5 hmuv

/-! ### Orbit 3 (`rep_3 = 18 = A01 ⊕ B00`, size 27): 124/127 Rigid + Unique 2-Flat Killed via `minors_2x3` -/

def orb3Q0 : Alt7 := ⟨true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false⟩
def orb3Q1 : Alt7 := ⟨false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩
def orb3Q2 : Alt7 := ⟨false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false⟩
def orb3Q3 : Alt7 := ⟨false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false⟩

theorem orb3Q_match :
    ∀ (r : Fin 4) (a b : Fin 7),
      restrictAltMat 7 (altMat (mm2x2Quad r)) 18 a b =
      alt7ToMat (match r.val with | 0 => orb3Q0 | 1 => orb3Q1 | 2 => orb3Q2 | _ => orb3Q3) a b := by
  decide

def orbit3AllowNone (L : Nat) : Bool := L == 0 || L == 2 || L == 33 || L == 35

theorem orbit3L2_certs_verified :
    checkTreeL2 orb3Q0 orb3Q1 orb3Q2 orb3Q3 orbit3AllowNone 7 0 orbit3L2Tree = true := by
  rfl

theorem orbit3_L2_33_mc_ge_5 :
    ¬ HasMC (fun r z => restrictMM2x2 18 false r (evalAffine (hyperplaneMap 6 33 false) z)) 4 := by
  intro hMC
  let proj3 : F2Matrix 3 4 := fun r' r =>
    match r'.val, r.val with
    | 0, 1 => true | 1, 2 => true | 2, 3 => true | _, _ => false
  have hproj := mc_output_linear_map proj3 hMC
  have heq : (fun r' z => xorSum 4 (fun r => proj3 r' r &&
      restrictMM2x2 18 false r (evalAffine (hyperplaneMap 6 33 false) z))) = orbit3MinorsSlice := by
    funext ⟨r', hr'⟩ z
    unfold orbit3MinorsSlice
    match r' with
    | 0 => simp [xorSum, proj3]
    | 1 => simp [xorSum, proj3]
    | 2 => simp [xorSum, proj3]
  rw [heq] at hproj
  exact orbit3MinorsSlice_mc_ge_5 hproj

theorem orbit3_mc_ge_6 : ¬ HasMC (restrictMM2x2 18 false) 5 := by
  intro hMC
  have hQ := restrictMM2x2_quad_of_alt7 18 orb3Q0 orb3Q1 orb3Q2 orb3Q3 orb3Q_match
  have hall := checkTreeL2_sound orb3Q0 orb3Q1 orb3Q2 orb3Q3 hQ orbit3AllowNone orbit3L2Tree orbit3L2_certs_verified
  rcases mc_first_gate_hyperplane_elim hMC with h4 | ⟨u, v, hu, hv, huv, helim⟩
  · exact hall ⟨1, by omega⟩ rfl (mc_input_affine_pullback (hyperplaneMap 6 1 false) h4)
  · have hmu := hyperplane_elim_to_mask7 u hu (fun T hT => helim 6 T false (Or.inl hT))
    have hmv := hyperplane_elim_to_mask7 v hv (fun T hT => helim 6 T false (Or.inr (Or.inl hT)))
    let uv : BitString 7 := fun i => xor (u i) (v i)
    have huv_ne : uv ≠ (fun _ => false) := by
      intro heq; apply huv; funext i
      have hi := congrFun heq i
      cases hu' : u i <;> cases hv' : v i <;> simp [uv, hu', hv'] at hi ⊢
    have hmuv := hyperplane_elim_to_mask7 uv huv_ne (fun T hT => helim 6 T false (Or.inr (Or.inr hT)))
    have hin : ∀ (z : BitString 7), z ≠ (fun _ => false) →
        HasMC (fun r y => restrictMM2x2 18 false r (evalAffine (hyperplaneMap 6 (encodeBits z).val false) y)) 4 →
        (encodeBits z).val = 2 ∨ (encodeBits z).val = 33 ∨ (encodeBits z).val = 35 := by
      intro z hz hmz
      cases h : orbit3AllowNone (encodeBits z).val
      · exact False.elim (hall (encodeBits z) h hmz)
      · have hne0 := encodeBits_nonzero hz
        unfold orbit3AllowNone at h
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        omega
    have hu_in := hin u hu hmu
    have hv_in := hin v hv hmv
    have huv_in := hin uv huv_ne hmuv
    have hne1 : (encodeBits u).val ≠ (encodeBits v).val := encodeBits_ne_of_ne huv
    have hne2 : (encodeBits u).val ≠ (encodeBits uv).val := by
      apply encodeBits_ne_of_ne; intro heq; apply hv; funext i
      have hi := congrFun heq i; dsimp only [uv] at hi
      cases hu' : u i <;> cases hv' : v i <;> simp [hu', hv'] at hi ⊢
    have hne3 : (encodeBits v).val ≠ (encodeBits uv).val := by
      apply encodeBits_ne_of_ne; intro heq; apply hu; funext i
      have hi := congrFun heq i; dsimp only [uv] at hi
      cases hu' : u i <;> cases hv' : v i <;> simp [hu', hv'] at hi ⊢
    have hhas33 : (encodeBits u).val = 33 ∨ (encodeBits v).val = 33 ∨ (encodeBits uv).val = 33 := by omega
    rcases hhas33 with h33 | h33 | h33
    · rw [h33] at hmu; exact orbit3_L2_33_mc_ge_5 hmu
    · rw [h33] at hmv; exact orbit3_L2_33_mc_ge_5 hmv
    · rw [h33] at hmuv; exact orbit3_L2_33_mc_ge_5 hmuv

/-! ### Orbit 4 (`rep_4 = 22 = A01 ⊕ A10 ⊕ B00`, size 108): 127/127 Rigid -/

def orb4Q0 : Alt7 := ⟨true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false⟩
def orb4Q1 : Alt7 := ⟨false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩
def orb4Q2 : Alt7 := ⟨false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false⟩
def orb4Q3 : Alt7 := ⟨false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false⟩

theorem orb4Q_match :
    ∀ (r : Fin 4) (a b : Fin 7),
      restrictAltMat 7 (altMat (mm2x2Quad r)) 22 a b =
      alt7ToMat (match r.val with | 0 => orb4Q0 | 1 => orb4Q1 | 2 => orb4Q2 | _ => orb4Q3) a b := by
  decide

theorem orbit4L2_certs_verified :
    checkTreeL2 orb4Q0 orb4Q1 orb4Q2 orb4Q3 (fun L => L == 0) 7 0 orbit4L2Tree = true := by
  rfl

theorem orbit4_mc_ge_6 : ¬ HasMC (restrictMM2x2 22 false) 5 := by
  intro hMC
  have hQ := restrictMM2x2_quad_of_alt7 22 orb4Q0 orb4Q1 orb4Q2 orb4Q3 orb4Q_match
  have hall := checkTreeL2_sound orb4Q0 orb4Q1 orb4Q2 orb4Q3 hQ (fun L => L == 0) orbit4L2Tree orbit4L2_certs_verified
  rcases mc_first_gate_hyperplane_elim hMC with h4 | ⟨u, _, hu, _, _, helim⟩
  · exact hall ⟨1, by omega⟩ rfl (mc_input_affine_pullback (hyperplaneMap 6 1 false) h4)
  · have hmu := hyperplane_elim_to_mask7 u hu (fun T hT => helim 6 T false (Or.inl hT))
    have hdis : ((encodeBits u).val == 0) = false := by
      cases h : ((encodeBits u).val == 0)
      · rfl
      · exact False.elim (encodeBits_nonzero hu (eq_of_beq h))
    exact hall (encodeBits u) hdis hmu

/-! ### Orbit 5 (`rep_5 = 102 = A01 ⊕ A10 ⊕ B01 ⊕ B10`, size 36): 127/127 Rigid -/

def orb5Q0 : Alt7 := ⟨false, false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false⟩
def orb5Q1 : Alt7 := ⟨false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩
def orb5Q2 : Alt7 := ⟨false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, true, false, false, false, false⟩
def orb5Q3 : Alt7 := ⟨false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false⟩

theorem orb5Q_match :
    ∀ (r : Fin 4) (a b : Fin 7),
      restrictAltMat 7 (altMat (mm2x2Quad r)) 102 a b =
      alt7ToMat (match r.val with | 0 => orb5Q0 | 1 => orb5Q1 | 2 => orb5Q2 | _ => orb5Q3) a b := by
  decide

theorem orbit5L2_certs_verified :
    checkTreeL2 orb5Q0 orb5Q1 orb5Q2 orb5Q3 (fun L => L == 0) 7 0 orbit5L2Tree = true := by
  rfl

theorem orbit5_mc_ge_6 : ¬ HasMC (restrictMM2x2 102 false) 5 := by
  intro hMC
  have hQ := restrictMM2x2_quad_of_alt7 102 orb5Q0 orb5Q1 orb5Q2 orb5Q3 orb5Q_match
  have hall := checkTreeL2_sound orb5Q0 orb5Q1 orb5Q2 orb5Q3 hQ (fun L => L == 0) orbit5L2Tree orbit5L2_certs_verified
  rcases mc_first_gate_hyperplane_elim hMC with h4 | ⟨u, _, hu, _, _, helim⟩
  · exact hall ⟨1, by omega⟩ rfl (mc_input_affine_pullback (hyperplaneMap 6 1 false) h4)
  · have hmu := hyperplane_elim_to_mask7 u hu (fun T hT => helim 6 T false (Or.inl hT))
    have hdis : ((encodeBits u).val == 0) = false := by
      cases h : ((encodeBits u).val == 0)
      · rfl
      · exact False.elim (encodeBits_nonzero hu (eq_of_beq h))
    exact hall (encodeBits u) hdis hmu

/-! ## Section 6: `Aut(MM_2x2)` (Order 432), 255-Orbit Reduction, and Flagship `mm2x2_mc_eq_7` -/

/-- Exact `GL_2(2)` enumeration matching `mm2x2_certificates.json` (`gl2_matrices[0..5]`). -/
def gl2Mat : Ix6 → F2Matrix 2 2
  | .i0 => fun i j => match i.val, j.val with | 0, 1 => true | 1, 0 => true | _, _ => false
  | .i1 => fun i j => match i.val, j.val with | 0, 1 => true | 1, 0 => true | 1, 1 => true | _, _ => false
  | .i2 => fun i j => decide (i = j)
  | .i3 => fun i j => match i.val, j.val with | 0, 0 => true | 1, 0 => true | 1, 1 => true | _, _ => false
  | .i4 => fun i j => match i.val, j.val with | 0, 0 => true | 0, 1 => true | 1, 1 => true | _, _ => false
  | .i5 => fun i j => match i.val, j.val with | 0, 0 => true | 0, 1 => true | 1, 0 => true | _, _ => false

def gl2Inv : Ix6 → Ix6
  | .i0 => .i0 | .i1 => .i5 | .i2 => .i2 | .i3 => .i3 | .i4 => .i4 | .i5 => .i1

def mat2Mul (A B : F2Matrix 2 2) : F2Matrix 2 2 :=
  fun i j => xor (A i ⟨0, by omega⟩ && B ⟨0, by omega⟩ j) (A i ⟨1, by omega⟩ && B ⟨1, by omega⟩ j)

def mat2T (A : F2Matrix 2 2) : F2Matrix 2 2 :=
  fun i j => A j i

def mat2Id : F2Matrix 2 2 := fun i j => decide (i = j)

theorem gl2_mul_inv (g : Ix6) : mat2Mul (gl2Mat g) (gl2Mat (gl2Inv g)) = mat2Id := by
  funext i j; cases g <;> revert i j <;> decide

theorem gl2_inv_mul (g : Ix6) : mat2Mul (gl2Mat (gl2Inv g)) (gl2Mat g) = mat2Id := by
  funext i j; cases g <;> revert i j <;> decide

theorem mat2Mul_id_left (A : F2Matrix 2 2) : mat2Mul mat2Id A = A := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  match i with
  | 0 => simp [mat2Mul, mat2Id]
  | 1 => simp [mat2Mul, mat2Id]

theorem mat2Mul_id_right (A : F2Matrix 2 2) : mat2Mul A mat2Id = A := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  match j with
  | 0 => simp [mat2Mul, mat2Id]
  | 1 => simp [mat2Mul, mat2Id]

theorem mat2Mul_assoc (A B C : F2Matrix 2 2) : mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
  funext i j
  unfold mat2Mul
  generalize A i ⟨0, by omega⟩ = a0; generalize A i ⟨1, by omega⟩ = a1
  generalize B ⟨0, by omega⟩ ⟨0, by omega⟩ = b00; generalize B ⟨0, by omega⟩ ⟨1, by omega⟩ = b01
  generalize B ⟨1, by omega⟩ ⟨0, by omega⟩ = b10; generalize B ⟨1, by omega⟩ ⟨1, by omega⟩ = b11
  generalize C ⟨0, by omega⟩ j = c0; generalize C ⟨1, by omega⟩ j = c1
  cases a0 <;> cases a1 <;> cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;> cases c0 <;> cases c1 <;> rfl

theorem mat2T_invol (A : F2Matrix 2 2) : mat2T (mat2T A) = A := rfl

theorem mat2T_id : mat2T mat2Id = mat2Id := by funext i j; revert i j; decide

theorem mat2T_mul (A B : F2Matrix 2 2) : mat2T (mat2Mul A B) = mat2Mul (mat2T B) (mat2T A) := by
  funext i j
  unfold mat2T mat2Mul
  rw [bool_and_comm (B ⟨0, by omega⟩ i), bool_and_comm (B ⟨1, by omega⟩ i)]

def bitsToA (x : BitString 8) : F2Matrix 2 2 := fun i j =>
  x ⟨2 * i.val + j.val, by omega⟩

def bitsToB (x : BitString 8) : F2Matrix 2 2 := fun i j =>
  x ⟨4 + 2 * i.val + j.val, by omega⟩

def abToBits (A B : F2Matrix 2 2) : BitString 8 := fun idx =>
  if h : idx.val < 4 then A ⟨idx.val / 2, by omega⟩ ⟨idx.val % 2, by omega⟩
  else B ⟨(idx.val - 4) / 2, by omega⟩ ⟨(idx.val - 4) % 2, by omega⟩

def pToBits (P : F2Matrix 2 2) : Fin 4 → Bool := fun r =>
  P ⟨r.val / 2, by omega⟩ ⟨r.val % 2, by omega⟩

theorem bitsToA_abToBits (A B : F2Matrix 2 2) : bitsToA (abToBits A B) = A := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  match i, j with
  | 0, 0 => simp [bitsToA, abToBits]
  | 0, 1 => simp [bitsToA, abToBits]
  | 1, 0 => simp [bitsToA, abToBits]
  | 1, 1 => simp [bitsToA, abToBits]

theorem bitsToB_abToBits (A B : F2Matrix 2 2) : bitsToB (abToBits A B) = B := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  match i, j with
  | 0, 0 => simp [bitsToB, abToBits]
  | 0, 1 => simp [bitsToB, abToBits]
  | 1, 0 => simp [bitsToB, abToBits]
  | 1, 1 => simp [bitsToB, abToBits]

theorem abToBits_bits (x : BitString 8) : abToBits (bitsToA x) (bitsToB x) = x := by
  funext ⟨k, hk⟩
  match k with
  | 0 => simp [abToBits, bitsToA]
  | 1 => simp [abToBits, bitsToA]
  | 2 => simp [abToBits, bitsToA]
  | 3 => simp [abToBits, bitsToA]
  | 4 => simp [abToBits, bitsToB]
  | 5 => simp [abToBits, bitsToB]
  | 6 => simp [abToBits, bitsToB]
  | 7 => simp [abToBits, bitsToB]

theorem mm2x2Spec_eq_mat2Mul (r : Fin 4) (x : BitString 8) :
    mm2x2Spec r x = pToBits (mat2Mul (bitsToA x) (bitsToB x)) r := by
  match r with
  | ⟨0, _⟩ => simp [mm2x2Spec, pToBits, mat2Mul, bitsToA, bitsToB]
  | ⟨1, _⟩ => simp [mm2x2Spec, pToBits, mat2Mul, bitsToA, bitsToB]
  | ⟨2, _⟩ => simp [mm2x2Spec, pToBits, mat2Mul, bitsToA, bitsToB]
  | ⟨3, _⟩ => simp [mm2x2Spec, pToBits, mat2Mul, bitsToA, bitsToB]

/-- Forward automorphism `φ_{U, V, W, sw}` in `Aut(MM_2x2)` (order `6 × 6 × 6 × 2 = 432`). -/
def autFwd (u v w : Ix6) (sw : Bool) (x : BitString 8) : BitString 8 :=
  let U := gl2Mat u; let V := gl2Mat v; let Vinv := gl2Mat (gl2Inv v); let W := gl2Mat w
  let A := bitsToA x; let B := bitsToB x
  if !sw then
    abToBits (mat2Mul (mat2Mul U A) Vinv) (mat2Mul (mat2Mul V B) W)
  else
    abToBits (mat2Mul (mat2Mul U (mat2T B)) Vinv) (mat2Mul (mat2Mul V (mat2T A)) W)

/-- Exact inverse automorphism `φ⁻¹_{U, V, W, sw}` in `Aut(MM_2x2)`. -/
def autInv (u v w : Ix6) (sw : Bool) (x : BitString 8) : BitString 8 :=
  let Uinv := gl2Mat (gl2Inv u); let V := gl2Mat v; let Vinv := gl2Mat (gl2Inv v); let Winv := gl2Mat (gl2Inv w)
  let A := bitsToA x; let B := bitsToB x
  if !sw then
    abToBits (mat2Mul (mat2Mul Uinv A) V) (mat2Mul (mat2Mul Vinv B) Winv)
  else
    abToBits (mat2Mul (mat2Mul (mat2T Winv) (mat2T B)) (mat2T Vinv))
             (mat2Mul (mat2Mul (mat2T V) (mat2T A)) (mat2T Uinv))

/-- Output linear action `Out_{U, W, sw}(P) = U P W` (or `U P^T W` when `sw = true`). -/
def outAction (u w : Ix6) (sw : Bool) (y : BitString 4) : BitString 4 :=
  let U := gl2Mat u; let W := gl2Mat w
  let P : F2Matrix 2 2 := fun i j => y ⟨2 * i.val + j.val, by omega⟩
  pToBits (mat2Mul (mat2Mul U (if !sw then P else mat2T P)) W)

theorem autFwd_autInv (u v w : Ix6) (sw : Bool) (x : BitString 8) :
    autFwd u v w sw (autInv u v w sw x) = x := by
  unfold autFwd autInv
  cases sw
  · simp only [Bool.not_false, ↓reduceIte, bitsToA_abToBits, bitsToB_abToBits]
    have hA : mat2Mul (mat2Mul (gl2Mat u) (mat2Mul (mat2Mul (gl2Mat (gl2Inv u)) (bitsToA x)) (gl2Mat v)))
        (gl2Mat (gl2Inv v)) = bitsToA x := by
      calc
        mat2Mul (mat2Mul (gl2Mat u) (mat2Mul (mat2Mul (gl2Mat (gl2Inv u)) (bitsToA x)) (gl2Mat v))) (gl2Mat (gl2Inv v))
          = mat2Mul (gl2Mat u) (mat2Mul (mat2Mul (mat2Mul (gl2Mat (gl2Inv u)) (bitsToA x)) (gl2Mat v)) (gl2Mat (gl2Inv v))) :=
            mat2Mul_assoc _ _ _
        _ = mat2Mul (gl2Mat u) (mat2Mul (mat2Mul (gl2Mat (gl2Inv u)) (bitsToA x)) (mat2Mul (gl2Mat v) (gl2Mat (gl2Inv v)))) := by
            rw [mat2Mul_assoc (mat2Mul (gl2Mat (gl2Inv u)) (bitsToA x))]
        _ = mat2Mul (gl2Mat u) (mat2Mul (gl2Mat (gl2Inv u)) (bitsToA x)) := by
            rw [gl2_mul_inv, mat2Mul_id_right]
        _ = mat2Mul (mat2Mul (gl2Mat u) (gl2Mat (gl2Inv u))) (bitsToA x) :=
            (mat2Mul_assoc _ _ _).symm
        _ = bitsToA x := by rw [gl2_mul_inv, mat2Mul_id_left]
    have hB : mat2Mul (mat2Mul (gl2Mat v) (mat2Mul (mat2Mul (gl2Mat (gl2Inv v)) (bitsToB x)) (gl2Mat (gl2Inv w))))
        (gl2Mat w) = bitsToB x := by
      calc
        mat2Mul (mat2Mul (gl2Mat v) (mat2Mul (mat2Mul (gl2Mat (gl2Inv v)) (bitsToB x)) (gl2Mat (gl2Inv w)))) (gl2Mat w)
          = mat2Mul (gl2Mat v) (mat2Mul (mat2Mul (mat2Mul (gl2Mat (gl2Inv v)) (bitsToB x)) (gl2Mat (gl2Inv w))) (gl2Mat w)) :=
            mat2Mul_assoc _ _ _
        _ = mat2Mul (gl2Mat v) (mat2Mul (mat2Mul (gl2Mat (gl2Inv v)) (bitsToB x)) (mat2Mul (gl2Mat (gl2Inv w)) (gl2Mat w))) := by
            rw [mat2Mul_assoc (mat2Mul (gl2Mat (gl2Inv v)) (bitsToB x))]
        _ = mat2Mul (gl2Mat v) (mat2Mul (gl2Mat (gl2Inv v)) (bitsToB x)) := by
            rw [gl2_inv_mul, mat2Mul_id_right]
        _ = mat2Mul (mat2Mul (gl2Mat v) (gl2Mat (gl2Inv v))) (bitsToB x) :=
            (mat2Mul_assoc _ _ _).symm
        _ = bitsToB x := by rw [gl2_mul_inv, mat2Mul_id_left]
    rw [hA, hB, abToBits_bits]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bitsToA_abToBits, bitsToB_abToBits]
    have hA : mat2Mul (mat2Mul (gl2Mat u) (mat2T (mat2Mul (mat2Mul (mat2T (gl2Mat v)) (mat2T (bitsToA x))) (mat2T (gl2Mat (gl2Inv u))))))
        (gl2Mat (gl2Inv v)) = bitsToA x := by
      rw [mat2T_mul, mat2T_mul, mat2T_invol, mat2T_invol, mat2T_invol]
      calc
        mat2Mul (mat2Mul (gl2Mat u) (mat2Mul (gl2Mat (gl2Inv u)) (mat2Mul (bitsToA x) (gl2Mat v)))) (gl2Mat (gl2Inv v))
          = mat2Mul (mat2Mul (mat2Mul (gl2Mat u) (gl2Mat (gl2Inv u))) (mat2Mul (bitsToA x) (gl2Mat v))) (gl2Mat (gl2Inv v)) := by
            rw [← mat2Mul_assoc (gl2Mat u)]
        _ = mat2Mul (mat2Mul (bitsToA x) (gl2Mat v)) (gl2Mat (gl2Inv v)) := by
            rw [gl2_mul_inv, mat2Mul_id_left]
        _ = mat2Mul (bitsToA x) (mat2Mul (gl2Mat v) (gl2Mat (gl2Inv v))) := mat2Mul_assoc _ _ _
        _ = bitsToA x := by rw [gl2_mul_inv, mat2Mul_id_right]
    have hB : mat2Mul (mat2Mul (gl2Mat v) (mat2T (mat2Mul (mat2Mul (mat2T (gl2Mat (gl2Inv w))) (mat2T (bitsToB x))) (mat2T (gl2Mat (gl2Inv v))))))
        (gl2Mat w) = bitsToB x := by
      rw [mat2T_mul, mat2T_mul, mat2T_invol, mat2T_invol, mat2T_invol]
      calc
        mat2Mul (mat2Mul (gl2Mat v) (mat2Mul (gl2Mat (gl2Inv v)) (mat2Mul (bitsToB x) (gl2Mat (gl2Inv w))))) (gl2Mat w)
          = mat2Mul (mat2Mul (mat2Mul (gl2Mat v) (gl2Mat (gl2Inv v))) (mat2Mul (bitsToB x) (gl2Mat (gl2Inv w)))) (gl2Mat w) := by
            rw [← mat2Mul_assoc (gl2Mat v)]
        _ = mat2Mul (mat2Mul (bitsToB x) (gl2Mat (gl2Inv w))) (gl2Mat w) := by
            rw [gl2_mul_inv, mat2Mul_id_left]
        _ = mat2Mul (bitsToB x) (mat2Mul (gl2Mat (gl2Inv w)) (gl2Mat w)) := mat2Mul_assoc _ _ _
        _ = bitsToB x := by rw [gl2_inv_mul, mat2Mul_id_right]
    rw [hA, hB, abToBits_bits]

/-- Exact `Aut(MM_2x2)` equivariance on all 432 group elements and all inputs `x : BitString 8`. -/
theorem mm2x2_autFwd_equivariant (u v w : Ix6) (sw : Bool) (x : BitString 8) (r : Fin 4) :
    mm2x2Spec r (autFwd u v w sw x) = outAction u w sw (fun q => mm2x2Spec q x) r := by
  rw [mm2x2Spec_eq_mat2Mul]
  unfold autFwd outAction
  have hP : (fun i j : Fin 2 => mm2x2Spec ⟨2 * i.val + j.val, by omega⟩ x) =
      mat2Mul (bitsToA x) (bitsToB x) := by
    funext ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => simp [mm2x2Spec, mat2Mul, bitsToA, bitsToB]
    | 0, 1 => simp [mm2x2Spec, mat2Mul, bitsToA, bitsToB]
    | 1, 0 => simp [mm2x2Spec, mat2Mul, bitsToA, bitsToB]
    | 1, 1 => simp [mm2x2Spec, mat2Mul, bitsToA, bitsToB]
  rw [hP]
  have hmid : ∀ (U A B W : F2Matrix 2 2),
      mat2Mul (mat2Mul (mat2Mul U A) (gl2Mat (gl2Inv v))) (mat2Mul (mat2Mul (gl2Mat v) B) W) =
      mat2Mul (mat2Mul U (mat2Mul A B)) W := by
    intro U A B W
    calc
      mat2Mul (mat2Mul (mat2Mul U A) (gl2Mat (gl2Inv v))) (mat2Mul (mat2Mul (gl2Mat v) B) W)
        = mat2Mul (mat2Mul U A) (mat2Mul (gl2Mat (gl2Inv v)) (mat2Mul (mat2Mul (gl2Mat v) B) W)) :=
          mat2Mul_assoc _ _ _
      _ = mat2Mul (mat2Mul U A) (mat2Mul (mat2Mul (gl2Mat (gl2Inv v)) (mat2Mul (gl2Mat v) B)) W) := by
          rw [← mat2Mul_assoc (gl2Mat (gl2Inv v))]
      _ = mat2Mul (mat2Mul U A) (mat2Mul (mat2Mul (mat2Mul (gl2Mat (gl2Inv v)) (gl2Mat v)) B) W) := by
          rw [← mat2Mul_assoc (gl2Mat (gl2Inv v))]
      _ = mat2Mul (mat2Mul U A) (mat2Mul B W) := by
          rw [gl2_inv_mul, mat2Mul_id_left]
      _ = mat2Mul (mat2Mul (mat2Mul U A) B) W := (mat2Mul_assoc _ _ _).symm
      _ = mat2Mul (mat2Mul U (mat2Mul A B)) W := by rw [mat2Mul_assoc U A B]
  cases sw
  · simp only [Bool.not_false, ↓reduceIte, bitsToA_abToBits, bitsToB_abToBits]
    rw [hmid]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bitsToA_abToBits, bitsToB_abToBits]
    rw [mat2T_mul, hmid]

theorem mat2Mul_zero_left (B : F2Matrix 2 2) : mat2Mul (fun _ _ => false) B = (fun _ _ => false) := by
  funext i j; rfl

theorem mat2Mul_zero_right (A : F2Matrix 2 2) : mat2Mul A (fun _ _ => false) = (fun _ _ => false) := by
  funext i j; simp [mat2Mul]

theorem mat2Mul_xor_left (A1 A2 B : F2Matrix 2 2) :
    mat2Mul (fun i j => xor (A1 i j) (A2 i j)) B =
    (fun i j => xor (mat2Mul A1 B i j) (mat2Mul A2 B i j)) := by
  funext i j; unfold mat2Mul; dsimp only
  generalize A1 i ⟨0, by omega⟩ = a0; generalize A2 i ⟨0, by omega⟩ = a0'
  generalize A1 i ⟨1, by omega⟩ = a1; generalize A2 i ⟨1, by omega⟩ = a1'
  generalize B ⟨0, by omega⟩ j = b0; generalize B ⟨1, by omega⟩ j = b1
  cases a0 <;> cases a0' <;> cases a1 <;> cases a1' <;> cases b0 <;> cases b1 <;> rfl

theorem mat2Mul_xor_right (A B1 B2 : F2Matrix 2 2) :
    mat2Mul A (fun i j => xor (B1 i j) (B2 i j)) =
    (fun i j => xor (mat2Mul A B1 i j) (mat2Mul A B2 i j)) := by
  funext i j; unfold mat2Mul; dsimp only
  generalize A i ⟨0, by omega⟩ = a0; generalize A i ⟨1, by omega⟩ = a1
  generalize B1 ⟨0, by omega⟩ j = b0; generalize B2 ⟨0, by omega⟩ j = b0'
  generalize B1 ⟨1, by omega⟩ j = b1; generalize B2 ⟨1, by omega⟩ j = b1'
  cases a0 <;> cases a1 <;> cases b0 <;> cases b0' <;> cases b1 <;> cases b1' <;> rfl

theorem autFwd_zero (u v w : Ix6) (sw : Bool) : autFwd u v w sw (zeroBit 8) = zeroBit 8 := by
  unfold autFwd
  have hA : bitsToA (zeroBit 8) = (fun _ _ => false) := rfl
  have hB : bitsToB (zeroBit 8) = (fun _ _ => false) := rfl
  have hT : mat2T (fun _ _ => false) = (fun _ _ => false) := rfl
  cases sw <;> simp [hA, hB, hT, mat2Mul_zero_left, mat2Mul_zero_right] <;>
    (funext ⟨k, hk⟩; match k with
      | 0 => simp [abToBits, zeroBit] | 1 => simp [abToBits, zeroBit]
      | 2 => simp [abToBits, zeroBit] | 3 => simp [abToBits, zeroBit]
      | 4 => simp [abToBits, zeroBit] | 5 => simp [abToBits, zeroBit]
      | 6 => simp [abToBits, zeroBit] | 7 => simp [abToBits, zeroBit])

theorem autFwd_xor (u v w : Ix6) (sw : Bool) (x y : BitString 8) :
    autFwd u v w sw (xorVec x y) = xorVec (autFwd u v w sw x) (autFwd u v w sw y) := by
  unfold autFwd
  have hA : bitsToA (xorVec x y) = (fun i j => xor (bitsToA x i j) (bitsToA y i j)) := rfl
  have hB : bitsToB (xorVec x y) = (fun i j => xor (bitsToB x i j) (bitsToB y i j)) := rfl
  cases sw
  · simp only [Bool.not_false, ↓reduceIte, hA, hB, mat2Mul_xor_right, mat2Mul_xor_left]
    funext ⟨k, hk⟩
    match k with
    | 0 => simp [abToBits, xorVec] | 1 => simp [abToBits, xorVec]
    | 2 => simp [abToBits, xorVec] | 3 => simp [abToBits, xorVec]
    | 4 => simp [abToBits, xorVec] | 5 => simp [abToBits, xorVec]
    | 6 => simp [abToBits, xorVec] | 7 => simp [abToBits, xorVec]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hA, hB]
    have hTA : mat2T (fun i j => xor (bitsToA x i j) (bitsToA y i j)) =
        (fun i j => xor (mat2T (bitsToA x) i j) (mat2T (bitsToA y) i j)) := rfl
    have hTB : mat2T (fun i j => xor (bitsToB x i j) (bitsToB y i j)) =
        (fun i j => xor (mat2T (bitsToB x) i j) (mat2T (bitsToB y) i j)) := rfl
    rw [hTA, hTB]
    simp only [mat2Mul_xor_right, mat2Mul_xor_left]
    funext ⟨k, hk⟩
    match k with
    | 0 => simp [abToBits, xorVec] | 1 => simp [abToBits, xorVec]
    | 2 => simp [abToBits, xorVec] | 3 => simp [abToBits, xorVec]
    | 4 => simp [abToBits, xorVec] | 5 => simp [abToBits, xorVec]
    | 6 => simp [abToBits, xorVec] | 7 => simp [abToBits, xorVec]

theorem autInv_zero (u v w : Ix6) (sw : Bool) : autInv u v w sw (zeroBit 8) = zeroBit 8 := by
  unfold autInv
  have hA : bitsToA (zeroBit 8) = (fun _ _ => false) := rfl
  have hB : bitsToB (zeroBit 8) = (fun _ _ => false) := rfl
  have hT : mat2T (fun _ _ => false) = (fun _ _ => false) := rfl
  cases sw <;> simp [hA, hB, hT, mat2Mul_zero_left, mat2Mul_zero_right] <;>
    (funext ⟨k, hk⟩; match k with
      | 0 => simp [abToBits, zeroBit] | 1 => simp [abToBits, zeroBit]
      | 2 => simp [abToBits, zeroBit] | 3 => simp [abToBits, zeroBit]
      | 4 => simp [abToBits, zeroBit] | 5 => simp [abToBits, zeroBit]
      | 6 => simp [abToBits, zeroBit] | 7 => simp [abToBits, zeroBit])

theorem autInv_xor (u v w : Ix6) (sw : Bool) (x y : BitString 8) :
    autInv u v w sw (xorVec x y) = xorVec (autInv u v w sw x) (autInv u v w sw y) := by
  unfold autInv
  have hA : bitsToA (xorVec x y) = (fun i j => xor (bitsToA x i j) (bitsToA y i j)) := rfl
  have hB : bitsToB (xorVec x y) = (fun i j => xor (bitsToB x i j) (bitsToB y i j)) := rfl
  cases sw
  · simp only [Bool.not_false, ↓reduceIte, hA, hB, mat2Mul_xor_right, mat2Mul_xor_left]
    funext ⟨k, hk⟩
    match k with
    | 0 => simp [abToBits, xorVec] | 1 => simp [abToBits, xorVec]
    | 2 => simp [abToBits, xorVec] | 3 => simp [abToBits, xorVec]
    | 4 => simp [abToBits, xorVec] | 5 => simp [abToBits, xorVec]
    | 6 => simp [abToBits, xorVec] | 7 => simp [abToBits, xorVec]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hA, hB]
    have hTA : mat2T (fun i j => xor (bitsToA x i j) (bitsToA y i j)) =
        (fun i j => xor (mat2T (bitsToA x) i j) (mat2T (bitsToA y) i j)) := rfl
    have hTB : mat2T (fun i j => xor (bitsToB x i j) (bitsToB y i j)) =
        (fun i j => xor (mat2T (bitsToB x) i j) (mat2T (bitsToB y) i j)) := rfl
    rw [hTA, hTB]
    simp only [mat2Mul_xor_right, mat2Mul_xor_left]
    funext ⟨k, hk⟩
    match k with
    | 0 => simp [abToBits, xorVec] | 1 => simp [abToBits, xorVec]
    | 2 => simp [abToBits, xorVec] | 3 => simp [abToBits, xorVec]
    | 4 => simp [abToBits, xorVec] | 5 => simp [abToBits, xorVec]
    | 6 => simp [abToBits, xorVec] | 7 => simp [abToBits, xorVec]

theorem outAction_zero (u w : Ix6) (sw : Bool) : outAction u w sw (zeroBit 4) = zeroBit 4 := by
  unfold outAction
  have hZ : (fun i j : Fin 2 => zeroBit 4 ⟨2 * i.val + j.val, by omega⟩) = (fun _ _ => false) := rfl
  have hTZ : mat2T (fun _ _ => false) = (fun _ _ => false) := rfl
  cases sw <;>
    (simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hZ, hTZ,
                mat2Mul_zero_left, mat2Mul_zero_right];
     funext ⟨r, hr⟩; match r with
       | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl)

theorem outAction_xor (u w : Ix6) (sw : Bool) (x y : BitString 4) :
    outAction u w sw (xorVec x y) = xorVec (outAction u w sw x) (outAction u w sw y) := by
  unfold outAction
  cases sw
  · simp only [Bool.not_false, ↓reduceIte, xorVec, mat2Mul_xor_right, mat2Mul_xor_left]
    funext ⟨r, hr⟩; match r with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, xorVec]
    have hT : mat2T (fun i j : Fin 2 => xor (x ⟨2 * i.val + j.val, by omega⟩) (y ⟨2 * i.val + j.val, by omega⟩)) =
        (fun i j : Fin 2 => xor (mat2T (fun a b : Fin 2 => x ⟨2 * a.val + b.val, by omega⟩) i j)
                                (mat2T (fun a b : Fin 2 => y ⟨2 * a.val + b.val, by omega⟩) i j)) := rfl
    rw [hT]
    simp only [mat2Mul_xor_right, mat2Mul_xor_left]
    funext ⟨r, hr⟩; match r with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl

/-- Orbit representatives `rep_0 .. rep_5` indexed by `Ix6`. -/
def orbitRepMask : Ix6 → Nat
  | .i0 => 1 | .i1 => 6 | .i2 => 17 | .i3 => 18 | .i4 => 22 | .i5 => 102

theorem orbitRep_mc_ge_6 (oid : Ix6) : ¬ HasMC (restrictMM2x2 (orbitRepMask oid) false) 5 := by
  cases oid
  · exact orbit0_mc_ge_6
  · exact orbit1_mc_ge_6
  · exact orbit2_mc_ge_6
  · exact orbit3_mc_ge_6
  · exact orbit4_mc_ge_6
  · exact orbit5_mc_ge_6

/-- Fast dot product of an 8-bit mask with a `BitString 8`. -/
def dotMask8 (M : Nat) (x : BitString 8) : Bool :=
  xorSum 8 (fun j => bitAt M j.val && x j)

/-- Basis-vector check certifying `<rep_{oid}, φ(x)> == <L, x>` for all `x ∈ F_2^8`. -/
def checkOrbitEntry (L : Nat) (e : OrbitMapEntry) : Bool :=
  let rep := orbitRepMask e.orbitId
  let chk := fun (idx : Fin 8) =>
    dotMask8 rep (autFwd e.uIdx e.vIdx e.wIdx e.swapFlag (unitBit idx)) == bitAt L idx.val
  chk ⟨0, by omega⟩ && chk ⟨1, by omega⟩ && chk ⟨2, by omega⟩ && chk ⟨3, by omega⟩ &&
  chk ⟨4, by omega⟩ && chk ⟨5, by omega⟩ && chk ⟨6, by omega⟩ && chk ⟨7, by omega⟩

def checkOrbitTree : (depth pfx : Nat) → BinTree (Option OrbitMapEntry) → Bool
  | 0, pfx, .leaf none => pfx == 0
  | 0, pfx, .leaf (some e) => checkOrbitEntry pfx e
  | d + 1, pfx, .node l r => checkOrbitTree d pfx l && checkOrbitTree d (pfx + 2 ^ d) r
  | _, _, _ => false

/-- Kernel-checked verification of all `255/255` nonzero mask orbit pullbacks in `Aut(MM_2x2)`. -/
theorem orbitMap255_verified : checkOrbitTree 8 0 orbitMapTree = true := by
  rfl

theorem checkOrbitEntry_sound (L : Nat) (e : OrbitMapEntry)
    (h : checkOrbitEntry L e = true) (x : BitString 8) :
    dotMask8 (orbitRepMask e.orbitId) (autFwd e.uIdx e.vIdx e.wIdx e.swapFlag x) = dotMask8 L x := by
  have hbasis : ∀ idx : Fin 8,
      dotMask8 (orbitRepMask e.orbitId) (autFwd e.uIdx e.vIdx e.wIdx e.swapFlag (unitBit idx)) =
      bitAt L idx.val := by
    unfold checkOrbitEntry at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro ⟨k, hk⟩
    match k with
    | 0 => exact h.1.1.1.1.1.1.1
    | 1 => exact h.1.1.1.1.1.1.2
    | 2 => exact h.1.1.1.1.1.2
    | 3 => exact h.1.1.1.1.2
    | 4 => exact h.1.1.1.2
    | 5 => exact h.1.1.2
    | 6 => exact h.1.2
    | 7 => exact h.2
  unfold dotMask8
  have hlin := fun j => f2_linear_eq_mulVec (autFwd e.uIdx e.vIdx e.wIdx e.swapFlag)
    (autFwd_zero _ _ _ _) (autFwd_xor _ _ _ _) x j
  have h1 : xorSum 8 (fun j => bitAt (orbitRepMask e.orbitId) j.val &&
      autFwd e.uIdx e.vIdx e.wIdx e.swapFlag x j) =
      xorSum 8 (fun j => xorSum 8 (fun i =>
        (bitAt (orbitRepMask e.orbitId) j.val && autFwd e.uIdx e.vIdx e.wIdx e.swapFlag (unitBit i) j) && x i)) := by
    apply xorSum_congr; intro j
    rw [hlin j]
    unfold mulVec
    rw [← xorSum_and_left]
    apply xorSum_congr; intro i
    exact (bool_and_assoc _ _ _).symm
  rw [h1, xorSum_swap]
  apply xorSum_congr; intro i
  rw [xorSum_and_right]
  congr 1
  exact hbasis i

/-- Any `x : BitString 8` satisfying `<L, x> = false` is reconstructed by `hyperplaneMap 7 L false`
    from its 7 non-MSB coordinates. -/
theorem hyperplaneMap_reconstruct {L : Nat} (hpos : 0 < L) (hlt : L < 256) (x : BitString 8)
    (hdot : dotMask8 L x = false) :
    let p : Fin 8 := ⟨msbNat 7 L, msbNat_lt 7 L⟩
    evalAffine (hyperplaneMap 7 L false) (fun q : Fin 7 => x (skipIdx p q)) = x := by
  intro p
  funext i
  by_cases hi : i = p
  · subst hi
    rw [evalAffine_hyperplaneMap_msb, bool_false_xor]
    unfold dotMask8 at hdot
    rw [xorSum_split_skipIdx p] at hdot
    have hp : bitAt L p.val = true := bitAt_msbNat 7 L hpos hlt
    rw [hp, bool_true_and] at hdot
    have h := congrArg (fun z => xor z (xorSum 7 (fun q => bitAt L (skipIdx p q).val && x (skipIdx p q)))) hdot
    dsimp only at h
    rw [bool_xor_cancel_right, bool_false_xor] at h
    exact h.symm
  · have hq : ∃ q : Fin 7, skipIdx p q = i := by
      by_cases hlt' : i.val < p.val
      · refine ⟨⟨i.val, by have := p.isLt; omega⟩, ?_⟩
        apply Fin.ext; unfold skipIdx; simp [hlt']
      · refine ⟨⟨i.val - 1, by have := i.isLt; have := p.isLt; have hne : i.val ≠ p.val := fun e => hi (Fin.ext e); omega⟩, ?_⟩
        apply Fin.ext; unfold skipIdx
        have hne : i.val ≠ p.val := fun e => hi (Fin.ext e)
        have hnot : ¬ (i.val - 1 < p.val) := by omega
        simp only [hnot, ↓reduceIte]
        omega
    obtain ⟨q, rfl⟩ := hq
    exact evalAffine_hyperplaneMap_skip (fun t : Fin 7 => x (skipIdx p t)) q

/-- Automorphism orbit reduction: if `<rep_{oid}, φ(x)> = <L, x>` on `F_2^8`, then
    `HasMC (restrictMM2x2 L false) k → HasMC (restrictMM2x2 (rep_{oid}) false) k`. -/
theorem mc_orbit_reduce {L k : Nat} (hpos : 0 < L) (hlt : L < 256) (e : OrbitMapEntry)
    (hdual : ∀ x : BitString 8, dotMask8 (orbitRepMask e.orbitId) (autFwd e.uIdx e.vIdx e.wIdx e.swapFlag x) = dotMask8 L x)
    (hMC : HasMC (restrictMM2x2 L false) k) :
    HasMC (restrictMM2x2 (orbitRepMask e.orbitId) false) k := by
  let pL : Fin 8 := ⟨msbNat 7 L, msbNat_lt 7 L⟩
  let rep := orbitRepMask e.orbitId
  let phiInv := autInv e.uIdx e.vIdx e.wIdx e.swapFlag
  -- Linear map S : BitString 7 → BitString 7 given by y ↦ proj_L(φ⁻¹(T_{rep,0}(y)))
  let gMap : BitString 7 → BitString 7 := fun y q =>
    phiInv (evalAffine (hyperplaneMap 7 rep false) y) (skipIdx pL q)
  have hg0 : gMap (zeroBit 7) = zeroBit 7 := by
    funext q
    dsimp only [gMap]
    have hT0 : evalAffine (hyperplaneMap 7 rep false) (zeroBit 7) = zeroBit 8 := by
      funext i; unfold evalAffine hyperplaneMap zeroBit
      simp only [ite_self, bool_false_xor]
      refine Eq.trans (xorSum_congr ?_) (xorSum_zero 7)
      intro j; exact bool_and_false _
    rw [hT0]
    exact congrFun (autInv_zero e.uIdx e.vIdx e.wIdx e.swapFlag) (skipIdx pL q)
  have hgXor : ∀ y1 y2 : BitString 7, gMap (xorVec y1 y2) = xorVec (gMap y1) (gMap y2) := by
    intro y1 y2; funext q
    dsimp only [gMap, xorVec]
    have hTxor : evalAffine (hyperplaneMap 7 rep false) (xorVec y1 y2) =
        xorVec (evalAffine (hyperplaneMap 7 rep false) y1) (evalAffine (hyperplaneMap 7 rep false) y2) := by
      funext i; unfold evalAffine hyperplaneMap xorVec
      simp only [ite_self, bool_false_xor]
      exact dotProd_xor_right _ _ _
    change phiInv (evalAffine (hyperplaneMap 7 rep false) (xorVec y1 y2)) (skipIdx pL q) = _
    rw [hTxor]
    exact congrFun (autInv_xor e.uIdx e.vIdx e.wIdx e.swapFlag _ _) (skipIdx pL q)
  let S : AffineMap 7 7 := {
    c := fun _ => false
    M := fun q j => gMap (unitBit j) q
  }
  have hS_eq : ∀ y : BitString 7, evalAffine S y = gMap y := by
    intro y; funext q
    unfold evalAffine S; dsimp only
    rw [bool_false_xor]
    exact (f2_linear_eq_mulVec gMap hg0 hgXor y q).symm
  let outM : F2Matrix 4 4 := fun r q => outAction e.uIdx e.wIdx e.swapFlag (unitBit q) r
  have hOut_eq : ∀ z : BitString 4, ∀ r : Fin 4,
      xorSum 4 (fun q => outM r q && z q) = outAction e.uIdx e.wIdx e.swapFlag z r := by
    intro z r
    exact (f2_linear_eq_mulVec (outAction e.uIdx e.wIdx e.swapFlag)
      (outAction_zero _ _ _) (outAction_xor _ _ _) z r).symm
  have hrep_pos : 0 < rep := by
    dsimp only [rep]; cases e.orbitId <;> decide
  have hrep_lt : rep < 256 := by
    dsimp only [rep]; cases e.orbitId <;> decide
  have hpull := mc_output_linear_map outM (mc_input_affine_pullback S hMC)
  have heq : (fun r y => xorSum 4 (fun q => outM r q && restrictMM2x2 L false q (evalAffine S y))) =
      restrictMM2x2 rep false := by
    funext r y
    rw [hOut_eq _ r]
    have hinner : (fun q => restrictMM2x2 L false q (evalAffine S y)) =
        (fun q => mm2x2Spec q (phiInv (evalAffine (hyperplaneMap 7 rep false) y))) := by
      funext q
      unfold restrictMM2x2
      rw [hS_eq y]
      have hdotL : dotMask8 L (phiInv (evalAffine (hyperplaneMap 7 rep false) y)) = false := by
        rw [← hdual, autFwd_autInv]
        exact hyperplaneMap_dot_eq hrep_pos hrep_lt false y
      have hrec := hyperplaneMap_reconstruct hpos hlt (phiInv (evalAffine (hyperplaneMap 7 rep false) y)) hdotL
      exact congrArg (mm2x2Spec q) hrec
    rw [hinner, ← mm2x2_autFwd_equivariant e.uIdx e.vIdx e.wIdx e.swapFlag _ r, autFwd_autInv]
    rfl
  rw [heq] at hpull
  exact hpull

theorem checkOrbitTree_sound_aux :
    ∀ (d pfx : Nat) (t : BinTree (Option OrbitMapEntry)),
      checkOrbitTree d pfx t = true →
      ∀ (off : Nat), off < 2 ^ d → 0 < pfx + off → pfx + off < 256 →
        ¬ HasMC (restrictMM2x2 (pfx + off) false) 5
  | 0, pfx, .leaf none, h, off, hoff, hpos, _ => by
    have ho : off = 0 := by simp at hoff; omega
    subst ho
    simp only [checkOrbitTree, beq_iff_eq] at h
    omega
  | 0, pfx, .leaf (some e), h, off, hoff, hpos, hlt => by
    have ho : off = 0 := by simp at hoff; omega
    subst ho
    simp only [checkOrbitTree, Nat.add_zero] at h hpos hlt ⊢
    intro hMC
    exact orbitRep_mc_ge_6 e.orbitId (mc_orbit_reduce hpos hlt e (checkOrbitEntry_sound pfx e h) hMC)
  | 0, _, .node _ _, h, _, _, _, _ => by cases h
  | d + 1, pfx, .leaf _, h, _, _, _, _ => by cases h
  | d + 1, pfx, .node l r, h, off, hoff, hpos, hlt => by
    simp only [checkOrbitTree, Bool.and_eq_true] at h
    by_cases hside : off < 2 ^ d
    · exact checkOrbitTree_sound_aux d pfx l h.1 off hside hpos hlt
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
      have hoff' : off - 2 ^ d < 2 ^ d := by omega
      have hsum : pfx + 2 ^ d + (off - 2 ^ d) = pfx + off := by omega
      have hres := checkOrbitTree_sound_aux d (pfx + 2 ^ d) r h.2 (off - 2 ^ d) hoff'
        (hsum.symm ▸ hpos) (hsum.symm ▸ hlt)
      rwa [hsum] at hres

/-- All 255 nonzero affine hyperplanes `L · x = b` (`b ∈ {false, true}`) of `MM_2x2`
    require at least 6 AND gates (`¬ HasMC (restrictMM2x2 L b) 5`). -/
theorem restrictMM2x2_mc_ge_6 (L : Fin 256) (hL : L.val ≠ 0) (b : Bool) :
    ¬ HasMC (restrictMM2x2 L.val b) 5 := by
  intro hMC
  have hMC0 : HasMC (restrictMM2x2 L.val false) 5 :=
    mc_quad_hyperplane_shift_invariant mm2x2Spec_isQuad b hMC
  have hres := checkOrbitTree_sound_aux 8 0 orbitMapTree orbitMap255_verified
    L.val L.isLt (by omega) (by simp [L.isLt])
  exact hres (by simpa using hMC0)

/-- **FLAGSHIP MAIN THEOREM (`mm2x2_mc_ge_7`):**
    NO arbitrary-depth Boolean XOR-AND-1 circuit with 6 AND gates can compute
    `2 × 2` binary matrix multiplication over `F_2` (`MC(MM_2x2) ≥ 7`). -/
theorem mm2x2_mc_ge_7 : ¬ HasMC mm2x2Spec 6 := by
  intro hMC
  rcases mc_first_gate_hyperplane_elim hMC with h5 | ⟨u, _, hu, _, _, helim⟩
  · exact orbit0_mc_ge_6 (mc_input_affine_pullback (hyperplaneMap 7 1 false) h5)
  · let L : Fin 256 := encodeBits u
    have hL_ne : L.val ≠ 0 := encodeBits_nonzero hu
    have hdot : ∀ y : BitString 7,
        xorSum 8 (fun i => u i && evalAffine (hyperplaneMap 7 L.val false) y i) = false := by
      intro y
      have hcongr : xorSum 8 (fun i => u i && evalAffine (hyperplaneMap 7 L.val false) y i) =
          xorSum 8 (fun i => bitAt L.val i.val && evalAffine (hyperplaneMap 7 L.val false) y i) := by
        apply xorSum_congr; intro i; rw [bitAt_encodeBits u i]
      rw [hcongr]
      exact hyperplaneMap_dot_eq (Nat.pos_of_ne_zero hL_ne) L.isLt false y
    have hsub := helim 7 (hyperplaneMap 7 L.val false) false (Or.inl hdot)
    exact restrictMM2x2_mc_ge_6 L hL_ne false hsub

/-- **FLAGSHIP EXACT THEOREM (`mm2x2_mc_eq_7`):**
    The exact arbitrary-depth multiplicative complexity of `2 × 2` binary matrix multiplication
    over `F_2` is `7`: Strassen's 7-AND circuit is optimal across all arbitrary-depth XOR-AND circuits. -/
theorem mm2x2_mc_eq_7 : HasMC mm2x2Spec 7 ∧ ¬ HasMC mm2x2Spec 6 :=
  ⟨mm2x2_mc_le_7, mm2x2_mc_ge_7⟩

/-! ## Section 7: Bonus Exact Corollaries (`GF(2^2)` and `Mul_3`) -/

/-- Exact `GF(2^2) = F_2[t] / ⟨t^2 + t + 1⟩` multiplication on `(a0, a1, b0, b1)`. -/
def gf4Spec : Fin 2 → BitString 4 → Bool
  | ⟨0, _⟩, x => xor (x ⟨0, by omega⟩ && x ⟨2, by omega⟩) (x ⟨1, by omega⟩ && x ⟨3, by omega⟩)
  | ⟨1, _⟩, x => xor (xor (x ⟨0, by omega⟩ && x ⟨3, by omega⟩) (x ⟨1, by omega⟩ && x ⟨2, by omega⟩))
                     (x ⟨1, by omega⟩ && x ⟨3, by omega⟩)

def gf4Quad (r : Fin 2) : QuadPoly 4 where
  const := false
  lin := fun _ => false
  quad := fun i j =>
    match r.val with
    | 0 => (i.val == 0 && j.val == 2) || (i.val == 1 && j.val == 3)
    | _ => (i.val == 0 && j.val == 3) || (i.val == 1 && j.val == 2) || (i.val == 1 && j.val == 3)

def gf4Circuit : BoolCircuit 4 2 3 where
  gates := fun j =>
    let masks : Nat × Nat := match j.val with
      | 0 => (1, 4)   -- a0 & b0
      | 1 => (2, 8)   -- a1 & b1
      | _ => (3, 12)  -- (a0 ^ a1) & (b0 ^ b1)
    { lConst := false, lIn := fun i => bitAt masks.1 i.val, lPrev := fun _ => false,
      rConst := false, rIn := fun i => bitAt masks.2 i.val, rPrev := fun _ => false }
  outputs := fun r =>
    { oConst := false, oIn := fun _ => false,
      oGate := fun j => bitAt (match r.val with | 0 => 3 | _ => 5) j.val }

theorem gf4_mc_le_3 : HasMC gf4Spec 3 := by
  have hdec : ∀ (k : Fin 16) (r : Fin 2), evalCircuit gf4Circuit (decodeBits k) r = gf4Spec r (decodeBits k) := by decide
  refine ⟨gf4Circuit, fun x r => ?_⟩
  have h := hdec (encodeBits x) r
  rwa [decodeBits_encodeBits] at h

theorem gf4_mc_ge_3 : ¬ HasMC gf4Spec 2 := by
  have hqdec : ∀ (k : Fin 16) (r : Fin 2), gf4Spec r (decodeBits k) = evalQuad (gf4Quad r) (decodeBits k) := by decide
  have hQ : ∀ r : Fin 2, ∃ Q : QuadPoly 4, (∀ x, gf4Spec r x = evalQuad Q x) ∧ altMat Q = altMat (gf4Quad r) := by
    intro r; refine ⟨gf4Quad r, fun x => ?_, rfl⟩
    have h := hqdec (encodeBits x) r; rwa [decodeBits_encodeBits] at h
  let pi : Fin 2 → Fin 4 := fun a => match a.val with | 0 => ⟨0, by omega⟩ | _ => ⟨0, by omega⟩
  let qi : Fin 2 → Fin 4 := fun a => match a.val with | 0 => ⟨2, by omega⟩ | _ => ⟨3, by omega⟩
  let inv : F2Matrix 2 2 := fun i j => decide (i = j)
  have hIndep := linIndepModAffine_of_inv_submatrix (fun r => altMat (gf4Quad r)) pi qi inv (by decide) hQ
  apply mc_gt_of_altMat_rigidity (fun r => altMat (gf4Quad r)) hQ hIndep
    (fun r => decide (r.val = 0)) ⟨⟨0, by omega⟩, rfl⟩
  intro w hw
  have hdiag : ∀ i : Fin 4, xorSum 2 (fun r => w r && altMat (gf4Quad r) i i) = false := by
    intro i; refine Eq.trans (xorSum_congr ?_) (xorSum_zero 2); intro r; rw [altMat_diag, bool_and_false]
  have hsymm : ∀ i j : Fin 4, xorSum 2 (fun r => w r && altMat (gf4Quad r) i j) =
      xorSum 2 (fun r => w r && altMat (gf4Quad r) j i) := by
    intro i j; apply xorSum_congr; intro r; rw [altMat_symm]
  apply not_hasF2Factor2_of_pfaffian hdiag hsymm ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
  have hdec : ∀ w0 w1 : Bool, w0 = true →
      pf4 (xor (w0 && altMat (gf4Quad ⟨0, by omega⟩) ⟨0, by omega⟩ ⟨1, by omega⟩) (w1 && altMat (gf4Quad ⟨1, by omega⟩) ⟨0, by omega⟩ ⟨1, by omega⟩))
          (xor (w0 && altMat (gf4Quad ⟨0, by omega⟩) ⟨0, by omega⟩ ⟨2, by omega⟩) (w1 && altMat (gf4Quad ⟨1, by omega⟩) ⟨0, by omega⟩ ⟨2, by omega⟩))
          (xor (w0 && altMat (gf4Quad ⟨0, by omega⟩) ⟨0, by omega⟩ ⟨3, by omega⟩) (w1 && altMat (gf4Quad ⟨1, by omega⟩) ⟨0, by omega⟩ ⟨3, by omega⟩))
          (xor (w0 && altMat (gf4Quad ⟨0, by omega⟩) ⟨1, by omega⟩ ⟨2, by omega⟩) (w1 && altMat (gf4Quad ⟨1, by omega⟩) ⟨1, by omega⟩ ⟨2, by omega⟩))
          (xor (w0 && altMat (gf4Quad ⟨0, by omega⟩) ⟨1, by omega⟩ ⟨3, by omega⟩) (w1 && altMat (gf4Quad ⟨1, by omega⟩) ⟨1, by omega⟩ ⟨3, by omega⟩))
          (xor (w0 && altMat (gf4Quad ⟨0, by omega⟩) ⟨2, by omega⟩ ⟨3, by omega⟩) (w1 && altMat (gf4Quad ⟨1, by omega⟩) ⟨2, by omega⟩ ⟨3, by omega⟩)) = true := by
    decide
  have hw0 : w ⟨0, by omega⟩ = true := by
    simp only [xorSum] at hw
    generalize w ⟨0, by omega⟩ = a at hw
    generalize w ⟨1, by omega⟩ = b at hw
    cases a <;> cases b <;> simp at hw ⊢
  simp only [xorSum, bool_false_xor]
  exact hdec (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) hw0

/-- Exact arbitrary-depth multiplicative complexity of `GF(2^2)` multiplication: `MC = 3`. -/
theorem gf4_mc_eq_3 : HasMC gf4Spec 3 ∧ ¬ HasMC gf4Spec 2 :=
  ⟨gf4_mc_le_3, gf4_mc_ge_3⟩

/-- Exact `3`-bit polynomial multiplication `Mul_3 : F_2^6 → F_2^5` on `(a0, a1, a2, b0, b1, b2)`. -/
def mul3Spec : Fin 5 → BitString 6 → Bool
  | ⟨0, _⟩, x => x ⟨0, by omega⟩ && x ⟨3, by omega⟩
  | ⟨1, _⟩, x => xor (x ⟨0, by omega⟩ && x ⟨4, by omega⟩) (x ⟨1, by omega⟩ && x ⟨3, by omega⟩)
  | ⟨2, _⟩, x => xor (xor (x ⟨0, by omega⟩ && x ⟨5, by omega⟩) (x ⟨1, by omega⟩ && x ⟨4, by omega⟩))
                     (x ⟨2, by omega⟩ && x ⟨3, by omega⟩)
  | ⟨3, _⟩, x => xor (x ⟨1, by omega⟩ && x ⟨5, by omega⟩) (x ⟨2, by omega⟩ && x ⟨4, by omega⟩)
  | ⟨4, _⟩, x => x ⟨2, by omega⟩ && x ⟨5, by omega⟩

def mul3Quad (r : Fin 5) : QuadPoly 6 where
  const := false
  lin := fun _ => false
  quad := fun i j =>
    match r.val with
    | 0 => i.val == 0 && j.val == 3
    | 1 => (i.val == 0 && j.val == 4) || (i.val == 1 && j.val == 3)
    | 2 => (i.val == 0 && j.val == 5) || (i.val == 1 && j.val == 4) || (i.val == 2 && j.val == 3)
    | 3 => (i.val == 1 && j.val == 5) || (i.val == 2 && j.val == 4)
    | _ => i.val == 2 && j.val == 5

def mul3Circuit : BoolCircuit 6 5 6 where
  gates := fun j =>
    let masks : Nat × Nat := match j.val with
      | 0 => (1, 8)   -- a0 & b0
      | 1 => (2, 16)  -- a1 & b1
      | 2 => (4, 32)  -- a2 & b2
      | 3 => (3, 24)  -- (a0 ^ a1) & (b0 ^ b1)
      | 4 => (5, 40)  -- (a0 ^ a2) & (b0 ^ b2)
      | _ => (6, 48)  -- (a1 ^ a2) & (b1 ^ b2)
    { lConst := false, lIn := fun i => bitAt masks.1 i.val, lPrev := fun _ => false,
      rConst := false, rIn := fun i => bitAt masks.2 i.val, rPrev := fun _ => false }
  outputs := fun r =>
    let oMask : Nat := match r.val with
      | 0 => 1 | 1 => 11 | 2 => 23 | 3 => 38 | _ => 4
    { oConst := false, oIn := fun _ => false, oGate := fun j => bitAt oMask j.val }

theorem mul3_mc_le_6 : HasMC mul3Spec 6 := by
  refine ⟨mul3Circuit, fun x ⟨r, hr⟩ => ?_⟩
  rw [depth1_evalCircuit mul3Circuit (fun _ _ => rfl) (fun _ _ => rfl)]
  match r with
  | 0 | 1 | 2 | 3 | 4 =>
    simp only [mul3Circuit, mul3Spec, xorSum, bitAt, bool_false_xor, bool_xor_false,
               bool_false_and]
    generalize x ⟨0, by omega⟩ = a0; generalize x ⟨1, by omega⟩ = a1
    generalize x ⟨2, by omega⟩ = a2; generalize x ⟨3, by omega⟩ = b0
    generalize x ⟨4, by omega⟩ = b1; generalize x ⟨5, by omega⟩ = b2
    revert a0 a1 a2 b0 b1 b2; decide

theorem mul3_mc_ge_6 : ¬ HasMC mul3Spec 5 := by
  have hQ : ∀ r : Fin 5, ∃ Q : QuadPoly 6, (∀ x, mul3Spec r x = evalQuad Q x) ∧ altMat Q = altMat (mul3Quad r) := by
    intro ⟨r, hr⟩; refine ⟨mul3Quad ⟨r, hr⟩, fun x => ?_, rfl⟩
    match r with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [mul3Spec, evalQuad, mul3Quad, xorSum]
      generalize x 0 = x0; generalize x 1 = x1; generalize x 2 = x2
      generalize x 3 = x3; generalize x 4 = x4; generalize x 5 = x5
      revert x0 x1 x2 x3 x4 x5; decide
  let pi : Fin 5 → Fin 6 := fun a => match a.val with
    | 0 => ⟨0, by omega⟩ | 1 => ⟨0, by omega⟩ | 2 => ⟨0, by omega⟩ | 3 => ⟨1, by omega⟩ | _ => ⟨2, by omega⟩
  let qi : Fin 5 → Fin 6 := fun a => match a.val with
    | 0 => ⟨3, by omega⟩ | 1 => ⟨4, by omega⟩ | 2 => ⟨5, by omega⟩ | 3 => ⟨5, by omega⟩ | _ => ⟨5, by omega⟩
  let inv : F2Matrix 5 5 := fun i j => decide (i = j)
  have hIndep := linIndepModAffine_of_inv_submatrix (fun r => altMat (mul3Quad r)) pi qi inv (by decide) hQ
  apply mc_gt_of_altMat_rigidity (fun r => altMat (mul3Quad r)) hQ hIndep
    (fun r => decide (r.val = 1 ∨ r.val = 2)) ⟨⟨1, by omega⟩, by decide⟩
  intro w hw
  have hdiag : ∀ i : Fin 6, xorSum 5 (fun r => w r && altMat (mul3Quad r) i i) = false := by
    intro i; refine Eq.trans (xorSum_congr ?_) (xorSum_zero 5); intro r; rw [altMat_diag, bool_and_false]
  have hsymm : ∀ i j : Fin 6, xorSum 5 (fun r => w r && altMat (mul3Quad r) i j) =
      xorSum 5 (fun r => w r && altMat (mul3Quad r) j i) := by
    intro i j; apply xorSum_congr; intro r; rw [altMat_symm]
  have hpf_dec : ∀ (w0 w1 w2 w3 w4 : Bool), xor w1 w2 = true →
      let M : Fin 6 → Fin 6 → Bool := fun i j =>
        xor (xor (xor (xor (w0 && altMat (mul3Quad ⟨0, by omega⟩) i j)
                           (w1 && altMat (mul3Quad ⟨1, by omega⟩) i j))
                      (w2 && altMat (mul3Quad ⟨2, by omega⟩) i j))
                 (w3 && altMat (mul3Quad ⟨3, by omega⟩) i j))
            (w4 && altMat (mul3Quad ⟨4, by omega⟩) i j)
      (pf4 (M ⟨0, by omega⟩ ⟨1, by omega⟩) (M ⟨0, by omega⟩ ⟨3, by omega⟩) (M ⟨0, by omega⟩ ⟨4, by omega⟩)
           (M ⟨1, by omega⟩ ⟨3, by omega⟩) (M ⟨1, by omega⟩ ⟨4, by omega⟩) (M ⟨3, by omega⟩ ⟨4, by omega⟩) = true) ∨
      (pf4 (M ⟨0, by omega⟩ ⟨1, by omega⟩) (M ⟨0, by omega⟩ ⟨4, by omega⟩) (M ⟨0, by omega⟩ ⟨5, by omega⟩)
           (M ⟨1, by omega⟩ ⟨4, by omega⟩) (M ⟨1, by omega⟩ ⟨5, by omega⟩) (M ⟨4, by omega⟩ ⟨5, by omega⟩) = true) := by
    decide
  have hodd : xor (w ⟨1, by omega⟩) (w ⟨2, by omega⟩) = true := by
    simp only [xorSum] at hw
    generalize w ⟨0, by omega⟩ = w0 at hw
    generalize w ⟨1, by omega⟩ = w1 at hw
    generalize w ⟨2, by omega⟩ = w2 at hw
    generalize w ⟨3, by omega⟩ = w3 at hw
    generalize w ⟨4, by omega⟩ = w4 at hw
    cases w0 <;> cases w1 <;> cases w2 <;> cases w3 <;> cases w4 <;> simp at hw ⊢
  rcases hpf_dec (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨2, by omega⟩) (w ⟨3, by omega⟩) (w ⟨4, by omega⟩) hodd with h1 | h2
  · apply not_hasF2Factor2_of_pfaffian hdiag hsymm ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
    simpa only [xorSum, bool_false_xor] using h1
  · apply not_hasF2Factor2_of_pfaffian hdiag hsymm ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩
    simpa only [xorSum, bool_false_xor] using h2

/-- Exact arbitrary-depth multiplicative complexity of 3-bit polynomial multiplication: `MC = 6`. -/
theorem mul3_mc_eq_6 : HasMC mul3Spec 6 ∧ ¬ HasMC mul3Spec 5 :=
  ⟨mul3_mc_le_6, mul3_mc_ge_6⟩

end QuadraticRigidity.MM2x2LowerBound
