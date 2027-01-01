import QuadraticRigidity.Prelims

/-!
# Exact Finite Witnesses for Vanishing-Ideal Compression and Bilinear Bounds

Kernel-verified Lean 4 (`v4.28.0`, `Init`-only, zero Mathlib, zero `sorry`,
zero `native_decide`, zero custom axioms) witnesses supporting the cubic rigidity
and vanishing-ideal separation results:

1. `s6_circulant_4and_exact`, `s6_circulant_depth2_4and_exact`, `s6_circulant_4and_not_formal_int`:
   4-AND circuits for the 6-variable circulant slice beating bilinear complexity 5 via `x_i^2 = x_i`.
2. `matmul2x2_strassen_winograd_7and_exact` and `f31_strassen_winograd_11and_exact`:
   Exact 7-AND Strassen-Winograd circuit for `MM_2x2` and 11-AND circuit for `f_{3,1}`.
3. `tr6_x13_4and_exact`, `tr6_x13_4and_formal_deg4_witness`, `tr6_x13_no_deg2_annihilator_of_f`,
   and `tr6_x13_no_deg2_annihilator_of_not_f`: Exact 4-AND depth-2 `Q * Q` circuit and
   algebraic-immunity `AI >= 3` certificates for `Tr_{F_{2^6}/F_2}(x^13)`.
4. `minors_2x3_bilinear_5and_exact` and `det3_f2_bilinear_8and_exact`:
   5-AND bilinear `2 x 3` minors and 8-AND bilinear `det_3` over `F_2`.
-/

namespace QuadraticRigidity.CubicWitnesses

open QuadraticRigidity.Prelims

/-! ## Part 1: 4-AND Depth-3 Vanishing-Ideal Circuit for `S6_circulant_C_slice` -/

/-- Target 6-variable circulant slice of `f_{3,1}` over `F_2`:
    `(a0*b0 ^ a1*b1)*c0 ^ (a0*b1 ^ a1*b0)*c1`. -/
def s6CirculantSpec (x0 x1 x2 x3 x4 x5 : Bool) : Bool :=
  (((x0 && x2) ^^ (x1 && x3)) && x4) ^^ (((x0 && x3) ^^ (x1 && x2)) && x5)

/-- Explicit 4-AND depth-3 Boolean circuit exploiting `x_i^2 = x_i` degree collapse
    (nominal degree 5 in `g3` collapses to ANF degree 3 over `F_2`). -/
def s6Circulant4And (x0 x1 x2 x3 x4 x5 : Bool) : Bool :=
  let g0 := (x1 ^^ x3) && (x1 ^^ x2 ^^ x3 ^^ x5)
  let g1 := (x3 ^^ x4) && (x0 ^^ x2)
  let g2 := (x2 ^^ x3 ^^ x5 ^^ g0 ^^ g1) && (x0 ^^ x1 ^^ x2 ^^ x3)
  let g3 := (x4 ^^ g0 ^^ g1) && (x0 ^^ x1 ^^ g2)
  g3

/-- Kernel-checked proof across all 64 Boolean inputs (zero axioms). -/
theorem s6_circulant_4and_exact :
    ∀ x0 x1 x2 x3 x4 x5 : Bool,
      s6Circulant4And x0 x1 x2 x3 x4 x5 = s6CirculantSpec x0 x1 x2 x3 x4 x5 := by
  decide

/-- Formal integer lift of `s6CirculantSpec` (degree 3 multilinear polynomial). -/
def s6CirculantSpecInt (x0 x1 x2 x3 x4 x5 : Int) : Int :=
  (x0 * x2 + x1 * x3) * x4 + (x0 * x3 + x1 * x2) * x5

/-- Formal integer lift of `s6Circulant4And` (replacing `^^` by `+` and `&&` by `*`). -/
def s6Circulant4AndInt (x0 x1 x2 x3 x4 x5 : Int) : Int :=
  let g0 := (x1 + x3) * (x1 + x2 + x3 + x5)
  let g1 := (x3 + x4) * (x0 + x2)
  let g2 := (x2 + x3 + x5 + g0 + g1) * (x0 + x1 + x2 + x3)
  let g3 := (x4 + g0 + g1) * (x0 + x1 + g2)
  g3

/-- Witness showing the formal integer lift diverges from the multilinear polynomial
    even on `{0, 1}^6` (`(1, 0, 1, 0, 1, 0)`), confirming the 4-AND compression relies
    strictly on Boolean idempotence (`x^2 = x`) and characteristic 2 (`2 = 0`). -/
theorem s6_circulant_4and_not_formal_int :
    s6Circulant4AndInt 1 0 1 0 1 0 ≠ s6CirculantSpecInt 1 0 1 0 1 0 := by
  decide

/-! ## Part 2: 11-AND Strassen-Winograd Circuit for Full Multi-Hot `f_{3,1}` (`n = 12`) -/

/-- Exact multi-hot `f_{3,1}(A, B, C) = sum_{p,q,r in {0,1}} A_{pq} B_{pr} C_{qr} mod 2`. -/
def f31MultiHotSpec
    (a00 a01 a10 a11 b00 b01 b10 b11 c00 c01 c10 c11 : Bool) : Bool :=
  let d00 := (a00 && b00) ^^ (a10 && b10)
  let d01 := (a00 && b01) ^^ (a10 && b11)
  let d10 := (a01 && b00) ^^ (a11 && b10)
  let d11 := (a01 && b01) ^^ (a11 && b11)
  (d00 && c00) ^^ (d01 && c01) ^^ (d10 && c10) ^^ (d11 && c11)

/-- Strassen-Winograd 7-AND matrix product `D = A^T B` over `F_2`. -/
def matMul2x2StrassenWinograd
    (a00 a01 a10 a11 b00 b01 b10 b11 : Bool) : Bool × Bool × Bool × Bool :=
  -- Treat M = A^T: m00=a00, m01=a10, m10=a01, m11=a11
  let m00 := a00
  let m01 := a10
  let m10 := a01
  let m11 := a11
  let s1 := m10 ^^ m11
  let s2 := s1 ^^ m00
  let s3 := m00 ^^ m10
  let s4 := m01 ^^ s2
  let t1 := b01 ^^ b00
  let t2 := b11 ^^ t1
  let t3 := b11 ^^ b01
  let t4 := t2 ^^ b10
  let p1 := m00 && b00
  let p2 := m01 && b10
  let p3 := s4 && b11
  let p4 := m11 && t4
  let p5 := s1 && t1
  let p6 := s2 && t2
  let p7 := s3 && t3
  let u1 := p1 ^^ p6
  let u2 := u1 ^^ p7
  let u3 := u1 ^^ p5
  let d00 := p1 ^^ p2
  let d01 := u3 ^^ p3
  let d10 := u2 ^^ p4
  let d11 := u2 ^^ p5
  (d00, d01, d10, d11)

/-- Exact Strassen-Winograd 7-AND identity over all `2^8 = 256` Boolean matrix pairs. -/
theorem matmul2x2_strassen_winograd_7and_exact :
    ∀ a00 a01 a10 a11 b00 b01 b10 b11 : Bool,
      matMul2x2StrassenWinograd a00 a01 a10 a11 b00 b01 b10 b11 =
        (((a00 && b00) ^^ (a10 && b10)),
         ((a00 && b01) ^^ (a10 && b11)),
         ((a01 && b00) ^^ (a11 && b10)),
         ((a01 && b01) ^^ (a11 && b11))) := by
  decide

/-- 11-AND Boolean circuit (`7` ANDs for `A^T B` plus `4` ANDs for dot product with `C`). -/
def f31StrassenWinograd11And
    (a00 a01 a10 a11 b00 b01 b10 b11 c00 c01 c10 c11 : Bool) : Bool :=
  let (d00, d01, d10, d11) := matMul2x2StrassenWinograd a00 a01 a10 a11 b00 b01 b10 b11
  (d00 && c00) ^^ (d01 && c01) ^^ (d10 && c10) ^^ (d11 && c11)

/-- Exact 11-AND proof for full multi-hot `f_{3,1}` across all `2^12 = 4,096` inputs. -/
theorem f31_strassen_winograd_11and_exact :
    ∀ a00 a01 a10 a11 b00 b01 b10 b11 c00 c01 c10 c11 : Bool,
      f31StrassenWinograd11And a00 a01 a10 a11 b00 b01 b10 b11 c00 c01 c10 c11 =
        f31MultiHotSpec a00 a01 a10 a11 b00 b01 b10 b11 c00 c01 c10 c11 := by
  intro a00 a01 a10 a11 b00 b01 b10 b11 c00 c01 c10 c11
  unfold f31StrassenWinograd11And f31MultiHotSpec
  rw [matmul2x2_strassen_winograd_7and_exact]

/-! ## Part 3: `AI = 3` Vanishing-Ideal Counterexample `Tr_{F_{2^6}/F_2}(x^13)` -/

/-- Exact 6-bit vector representation of `F_{2^6} = F_2[t] / <t^6 + t + 1>`. -/
abbrev GF64 := Bool × Bool × Bool × Bool × Bool × Bool

def gf64Add (a b : GF64) : GF64 :=
  (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2.1 b.2.2.1,
   xor a.2.2.2.1 b.2.2.2.1, xor a.2.2.2.2.1 b.2.2.2.2.1, xor a.2.2.2.2.2 b.2.2.2.2.2)

/-- Multiply by `t` modulo `t^6 + t + 1`. -/
def gf64MulT (a : GF64) : GF64 :=
  let (a0, a1, a2, a3, a4, a5) := a
  (a5, xor a0 a5, a1, a2, a3, a4)

/-- Exact field multiplication in `F_{2^6} = F_2[t] / <t^6 + t + 1>`. -/
def gf64Mul (a b : GF64) : GF64 :=
  let a1 := gf64MulT a
  let a2 := gf64MulT a1
  let a3 := gf64MulT a2
  let a4 := gf64MulT a3
  let a5 := gf64MulT a4
  let z : GF64 := (false, false, false, false, false, false)
  let s0 := if b.1 then a else z
  let s1 := if b.2.1 then gf64Add s0 a1 else s0
  let s2 := if b.2.2.1 then gf64Add s1 a2 else s1
  let s3 := if b.2.2.2.1 then gf64Add s2 a3 else s2
  let s4 := if b.2.2.2.2.1 then gf64Add s3 a4 else s3
  if b.2.2.2.2.2 then gf64Add s4 a5 else s4

def gf64Sq (a : GF64) : GF64 := gf64Mul a a

/-- Exact `x^13 = x * x^4 * x^8` in `F_{2^6}`. -/
def gf64Pow13 (a : GF64) : GF64 :=
  let a2 := gf64Sq a
  let a4 := gf64Sq a2
  let a8 := gf64Sq a4
  gf64Mul a (gf64Mul a4 a8)

/-- Field trace `Tr_{F_{2^6}/F_2}(a) = a + a^2 + a^4 + a^8 + a^16 + a^32` (returns constant bit). -/
def trGF64 (a : GF64) : Bool :=
  let a2 := gf64Sq a
  let a4 := gf64Sq a2
  let a8 := gf64Sq a4
  let a16 := gf64Sq a8
  let a32 := gf64Sq a16
  let s := gf64Add (gf64Add (gf64Add a a2) (gf64Add a4 a8)) (gf64Add a16 a32)
  s.1

def fin64ToGF64 (x : Fin 64) : GF64 :=
  (bitAt x.val 0, bitAt x.val 1, bitAt x.val 2, bitAt x.val 3, bitAt x.val 4, bitAt x.val 5)

/-- Specification of `f(x) = Tr_{F_{2^6}/F_2}(x^13)` modulo `x^6 + x + 1`. -/
def tr6_x13 (x : Fin 64) : Bool :=
  trGF64 (gf64Pow13 (fin64ToGF64 x))

/-- Exact 4-AND depth-2 `Q * Q` Boolean circuit witness computing `tr6_x13`. -/
def tr6_x13_4and (x : Fin 64) : Bool :=
  let x0 := bitAt x.val 0
  let x1 := bitAt x.val 1
  let x2 := bitAt x.val 2
  let x3 := bitAt x.val 3
  let x4 := bitAt x.val 4
  let x5 := bitAt x.val 5
  let g0 := (xor x0 x1) && (xor (xor (xor (xor x0 x1) x2) x3) x4)
  let g1 := x3 && (xor (xor x2 x4) x5)
  let g2 := (xor x3 x5) && (xor (xor (xor x2 x3) x4) x5)
  let g3 := (xor (xor x4 g0) g1) && (xor (xor (xor x1 x4) g1) g2)
  xor (xor (xor (xor x0 x3) x4) g0) g3

/-- Kernel-checked proof that the 4-AND depth-2 `Q * Q` circuit equals `Tr_{F_{2^6}/F_2}(x^13)`
    on all 64 inputs (beating its formal-degree-3 complexity of 5). -/
theorem tr6_x13_4and_exact : ∀ x : Fin 64, tr6_x13_4and x = tr6_x13 x := by
  decide

/-- Formal `t^4` coefficient of `tr6_x13_4and` evaluated along `x_i = a_i * t` in the formal
    polynomial ring `F_2[t]` (WITHOUT `t^2 = t` idempotence). -/
def formalT4Coeff_tr6_x13_4and (a0 a1 a2 a3 a4 a5 : Bool) : Bool :=
  let c2_g0 := (xor a0 a1) && (xor (xor (xor (xor a0 a1) a2) a3) a4)
  let c2_g1 := a3 && (xor (xor a2 a4) a5)
  let c2_g2 := (xor a3 a5) && (xor (xor (xor a2 a3) a4) a5)
  (xor c2_g0 c2_g1) && (xor c2_g1 c2_g2)

/-- Formal witness along `x = (0, 0, t, t, 0, 0)` proving `tr6_x13_4and` has nonzero formal
    degree-4 term `t^4` in `F_2[x_0..x_5]` and collapses to degree 3 only via `x_i^2 = x_i`. -/
theorem tr6_x13_4and_formal_deg4_witness :
    formalT4Coeff_tr6_x13_4and false false true true false false = true := by
  decide

/-- Evaluation of the `j`-th degree-`≤ 2` monomial on `F_2^6` (`1 + 6 + 15 = 22` monomials). -/
def evalDeg2Mon6 (j : Fin 22) (x : Fin 64) : Bool :=
  match j.val with
  | 0 => true
  | 1 => bitAt x.val 0
  | 2 => bitAt x.val 1
  | 3 => bitAt x.val 2
  | 4 => bitAt x.val 3
  | 5 => bitAt x.val 4
  | 6 => bitAt x.val 5
  | 7 => bitAt x.val 0 && bitAt x.val 1
  | 8 => bitAt x.val 0 && bitAt x.val 2
  | 9 => bitAt x.val 0 && bitAt x.val 3
  | 10 => bitAt x.val 0 && bitAt x.val 4
  | 11 => bitAt x.val 0 && bitAt x.val 5
  | 12 => bitAt x.val 1 && bitAt x.val 2
  | 13 => bitAt x.val 1 && bitAt x.val 3
  | 14 => bitAt x.val 1 && bitAt x.val 4
  | 15 => bitAt x.val 1 && bitAt x.val 5
  | 16 => bitAt x.val 2 && bitAt x.val 3
  | 17 => bitAt x.val 2 && bitAt x.val 4
  | 18 => bitAt x.val 2 && bitAt x.val 5
  | 19 => bitAt x.val 3 && bitAt x.val 4
  | 20 => bitAt x.val 3 && bitAt x.val 5
  | _ => bitAt x.val 4 && bitAt x.val 5

/-- Evaluation of an arbitrary degree-`≤ 2` Boolean polynomial `c : Fin 22 → Bool` on `F_2^6`. -/
def evalDeg2Poly6 (c : Fin 22 → Bool) (x : Fin 64) : Bool :=
  xorSum 22 (fun j => evalDeg2Mon6 j x && c j)

def tr6Pts1 : Fin 22 → Fin 64
  | ⟨0, _⟩ => ⟨3, by omega⟩ | ⟨1, _⟩ => ⟨5, by omega⟩ | ⟨2, _⟩ => ⟨7, by omega⟩
  | ⟨3, _⟩ => ⟨8, by omega⟩ | ⟨4, _⟩ => ⟨10, by omega⟩ | ⟨5, _⟩ => ⟨13, by omega⟩
  | ⟨6, _⟩ => ⟨17, by omega⟩ | ⟨7, _⟩ => ⟨18, by omega⟩ | ⟨8, _⟩ => ⟨21, by omega⟩
  | ⟨9, _⟩ => ⟨27, by omega⟩ | ⟨10, _⟩ => ⟨29, by omega⟩ | ⟨11, _⟩ => ⟨30, by omega⟩
  | ⟨12, _⟩ => ⟨33, by omega⟩ | ⟨13, _⟩ => ⟨34, by omega⟩ | ⟨14, _⟩ => ⟨35, by omega⟩
  | ⟨15, _⟩ => ⟨37, by omega⟩ | ⟨16, _⟩ => ⟨39, by omega⟩ | ⟨17, _⟩ => ⟨41, by omega⟩
  | ⟨18, _⟩ => ⟨42, by omega⟩ | ⟨19, _⟩ => ⟨44, by omega⟩ | ⟨20, _⟩ => ⟨49, by omega⟩
  | _ => ⟨55, by omega⟩

def tr6E1InvMasks : Fin 22 → Nat
  | ⟨0, _⟩ => 3614249 | ⟨1, _⟩ => 3601966 | ⟨2, _⟩ => 3926725 | ⟨3, _⟩ => 408773
  | ⟨4, _⟩ => 3614241 | ⟨5, _⟩ => 3935529 | ⟨6, _⟩ => 879850 | ⟨7, _⟩ => 3816131
  | ⟨8, _⟩ => 519360 | ⟨9, _⟩ => 4053725 | ⟨10, _⟩ => 4054382 | ⟨11, _⟩ => 830701
  | ⟨12, _⟩ => 118784 | ⟨13, _⟩ => 3926749 | ⟨14, _⟩ => 3195205 | ⟨15, _⟩ => 98310
  | ⟨16, _⟩ => 720094 | ⟨17, _⟩ => 119109 | ⟨18, _⟩ => 81925 | ⟨19, _⟩ => 1314
  | ⟨20, _⟩ => 584956 | _ => 1163335

def tr6E1 : F2Matrix 22 22 := fun k j => evalDeg2Mon6 j (tr6Pts1 k)
def tr6E1Inv : F2Matrix 22 22 := maskMat tr6E1InvMasks

theorem tr6_x13_pts1_on_support : ∀ k : Fin 22, tr6_x13 (tr6Pts1 k) = true := by
  decide

theorem tr6_x13_E1_left_inv :
    ∀ i j : Fin 22, xorSum 22 (fun k => tr6E1Inv i k && tr6E1 k j) = decide (i = j) := by
  decide

/-- Machine-checked proof that `Tr_{F_{2^6}/F_2}(x^13)` has ZERO nonzero degree-`≤ 2`
    annihilators (`Ann_2(f) = {0}`). -/
theorem tr6_x13_no_deg2_annihilator_of_f (c : Fin 22 → Bool)
    (hann : ∀ x : Fin 64, tr6_x13 x = true → evalDeg2Poly6 c x = false) :
    ∀ j : Fin 22, c j = false :=
  f2_left_inv_kernel_zero tr6E1Inv tr6E1 tr6_x13_E1_left_inv c
    (fun k => hann (tr6Pts1 k) (tr6_x13_pts1_on_support k))

def tr6Pts0 : Fin 22 → Fin 64
  | ⟨0, _⟩ => ⟨0, by omega⟩ | ⟨1, _⟩ => ⟨1, by omega⟩ | ⟨2, _⟩ => ⟨2, by omega⟩
  | ⟨3, _⟩ => ⟨4, by omega⟩ | ⟨4, _⟩ => ⟨6, by omega⟩ | ⟨5, _⟩ => ⟨9, by omega⟩
  | ⟨6, _⟩ => ⟨11, by omega⟩ | ⟨7, _⟩ => ⟨12, by omega⟩ | ⟨8, _⟩ => ⟨14, by omega⟩
  | ⟨9, _⟩ => ⟨15, by omega⟩ | ⟨10, _⟩ => ⟨16, by omega⟩ | ⟨11, _⟩ => ⟨19, by omega⟩
  | ⟨12, _⟩ => ⟨20, by omega⟩ | ⟨13, _⟩ => ⟨22, by omega⟩ | ⟨14, _⟩ => ⟨23, by omega⟩
  | ⟨15, _⟩ => ⟨24, by omega⟩ | ⟨16, _⟩ => ⟨32, by omega⟩ | ⟨17, _⟩ => ⟨36, by omega⟩
  | ⟨18, _⟩ => ⟨38, by omega⟩ | ⟨19, _⟩ => ⟨40, by omega⟩ | ⟨20, _⟩ => ⟨43, by omega⟩
  | _ => ⟨48, by omega⟩

def tr6E0InvMasks : Fin 22 → Nat
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 9
  | ⟨4, _⟩ => 24257 | ⟨5, _⟩ => 1025 | ⟨6, _⟩ => 65537 | ⟨7, _⟩ => 509
  | ⟨8, _⟩ => 23581 | ⟨9, _⟩ => 24291 | ⟨10, _⟩ => 15843 | ⟨11, _⟩ => 1990296
  | ⟨12, _⟩ => 29 | ⟨13, _⟩ => 408 | ⟨14, _⟩ => 12312 | ⟨15, _⟩ => 393240
  | ⟨16, _⟩ => 24137 | ⟨17, _⟩ => 5129 | ⟨18, _⟩ => 196617 | ⟨19, _⟩ => 56001
  | ⟨20, _⟩ => 614081 | _ => 2163713

def tr6E0 : F2Matrix 22 22 := fun k j => evalDeg2Mon6 j (tr6Pts0 k)
def tr6E0Inv : F2Matrix 22 22 := maskMat tr6E0InvMasks

theorem tr6_x13_pts0_off_support : ∀ k : Fin 22, tr6_x13 (tr6Pts0 k) = false := by
  decide

theorem tr6_x13_E0_left_inv :
    ∀ i j : Fin 22, xorSum 22 (fun k => tr6E0Inv i k && tr6E0 k j) = decide (i = j) := by
  decide

/-- Machine-checked proof that `1 ⊕ Tr_{F_{2^6}/F_2}(x^13)` has ZERO nonzero degree-`≤ 2`
    annihilators (`Ann_2(1 ⊕ f) = {0}`), certifying maximum Algebraic Immunity `AI ≥ 3`. -/
theorem tr6_x13_no_deg2_annihilator_of_not_f (c : Fin 22 → Bool)
    (hann : ∀ x : Fin 64, tr6_x13 x = false → evalDeg2Poly6 c x = false) :
    ∀ j : Fin 22, c j = false :=
  f2_left_inv_kernel_zero tr6E0Inv tr6E0 tr6_x13_E0_left_inv c
    (fun k => hann (tr6Pts0 k) (tr6_x13_pts0_off_support k))

/-! ## Part 4: Depth-2 `S6_circulant` 4-AND Witness and 8-AND Bilinear `det_3` Witness -/

/-- Depth-2 4-AND `Q * Q` witness for `S6_circulant` (depth-2 sharpening of the depth-3 witness). -/
def s6_circulant_d2_4and (x0 x1 x2 x3 x4 x5 : Bool) : Bool :=
  let g0 := (xor (xor (xor x2 x3) x4) x5) && (xor (xor (xor x0 x1) x2) x3)
  let g1 := (xor x3 x4) && (xor (xor (xor x0 x2) x3) x4)
  let g2 := (xor x2 x5) && (xor x1 x3)
  let g3 := (xor (xor x1 g1) g2) && (xor (xor (xor (xor (xor x1 x2) x3) g0) g1) g2)
  xor (xor (xor x1 g1) g2) g3

theorem s6_circulant_depth2_4and_exact :
    ∀ x0 x1 x2 x3 x4 x5 : Bool,
      s6_circulant_d2_4and x0 x1 x2 x3 x4 x5 =
        s6CirculantSpec x0 x1 x2 x3 x4 x5 := by
  decide

/-- Exact 5-AND strictly bilinear circuit computing all three `2 × 2` minors of a `2 × 3`
    binary matrix `(m10, m11, m12; m20, m21, m22)` over `F_2`. -/
def minors2x3_bilinear_5and (m10 m11 m12 m20 m21 m22 : Bool) : Bool × Bool × Bool :=
  let p0 := m12 && (xor (xor m20 m21) m22)
  let p1 := m11 && m20
  let p2 := m10 && m21
  let p3 := (xor m10 m12) && (xor m21 m22)
  let p4 := (xor (xor m10 m11) m12) && m22
  (xor p1 p2, xor (xor p0 p2) p3, xor (xor p2 p3) p4)

theorem minors_2x3_bilinear_5and_exact :
    ∀ m10 m11 m12 m20 m21 m22 : Bool,
      minors2x3_bilinear_5and m10 m11 m12 m20 m21 m22 =
        (xor (m10 && m21) (m11 && m20),
         xor (m10 && m22) (m12 && m20),
         xor (m11 && m22) (m12 && m21)) := by
  decide

/-- Exact `3 × 3` determinant / permanent over `F_2`. -/
def det3F2Spec (m00 m01 m02 m10 m11 m12 m20 m21 m22 : Bool) : Bool :=
  xor (xor (xor (xor (xor (m00 && m11 && m22) (m00 && m12 && m21))
                     (m01 && m10 && m22))
                (m01 && m12 && m20))
           (m02 && m10 && m21))
      (m02 && m11 && m20)

/-- Exact 8-AND strictly bilinear cofactor circuit for `det_3 / perm_3` over `F_2`
    (5 bilinear ANDs for the three `2 × 2` minors + 3 top-row ANDs, beating naive 9-AND Laplace). -/
def det3F2_bilinear_8and (m00 m01 m02 m10 m11 m12 m20 m21 m22 : Bool) : Bool :=
  let (min0, min1, min2) := minors2x3_bilinear_5and m10 m11 m12 m20 m21 m22
  xor (xor (m00 && min2) (m01 && min1)) (m02 && min0)

theorem det3_f2_bilinear_8and_exact :
    ∀ m00 m01 m02 m10 m11 m12 m20 m21 m22 : Bool,
      det3F2_bilinear_8and m00 m01 m02 m10 m11 m12 m20 m21 m22 =
        det3F2Spec m00 m01 m02 m10 m11 m12 m20 m21 m22 := by
  decide

end QuadraticRigidity.CubicWitnesses
