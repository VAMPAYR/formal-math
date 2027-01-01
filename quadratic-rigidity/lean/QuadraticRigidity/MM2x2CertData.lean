/-!
# Compact Kernel-Verifiable Certificate Tables for `MM_2x2` Arbitrary-Depth Lower Bound

Deterministically generated reflection certificate tables checked directly by the Lean 4 kernel.
Contains:
1. All `255` nonzero-mask orbit reduction witnesses `(orbitId, U, V, W, swapFlag)` in `Aut(MM_2x2)` (order `432`).
2. All `626` dimension-4 rigidity certificates across Orbits `1..5` (`124 + 124 + 124 + 127 + 127`),
   each carrying its `4×4` quadratic-coordinate linear-independence witness, dual blocker `u`,
   and all `8` odd-dot `4`-tuples certifying non-vanishing `4×4` Pfaffians (`5,008` minor proofs).
3. All `63` Orbit-3 `2×3`-minors `L3` rigidity certificates, each carrying its `3×3` linear-independence
   witness, dual blocker `u`, and all `4` odd-dot `4`-tuples (`252` minor proofs).

Pure data only (core `Init`, zero Mathlib, zero `sorry`, zero axioms).
-/

namespace QuadraticRigidity.MM2x2CertData

/-- Small finite index types enabling O(1) `casesOn` reduction inside the Lean 4 kernel. -/
inductive Ix3 where | i0 | i1 | i2 deriving DecidableEq
inductive Ix4 where | i0 | i1 | i2 | i3 deriving DecidableEq
inductive Ix5 where | i0 | i1 | i2 | i3 | i4 deriving DecidableEq
inductive Ix6 where | i0 | i1 | i2 | i3 | i4 | i5 deriving DecidableEq
inductive Ix7 where | i0 | i1 | i2 | i3 | i4 | i5 | i6 deriving DecidableEq
inductive Ix8 where | i0 | i1 | i2 | i3 | i4 | i5 | i6 | i7 deriving DecidableEq

/-- Complete binary tree for O(N) single-pass reflection verification without lookup overhead. -/
inductive BinTree (α : Type) where
  | leaf : α → BinTree α
  | node : BinTree α → BinTree α → BinTree α

/-- Automorphism witness mapping a nonzero 8-bit mask `L` to its orbit representative `rep_{orbitId}`. -/
structure OrbitMapEntry where
  orbitId : Ix6
  uIdx : Ix6
  vIdx : Ix6
  wIdx : Ix6
  swapFlag : Bool

structure Pair5 where
  a : Ix5
  b : Ix5

structure Pair6 where
  a : Ix6
  b : Ix6

structure Quad4Ix5 where
  v0 : Ix5
  v1 : Ix5
  v2 : Ix5
  v3 : Ix5

structure Quad4Ix6 where
  v0 : Ix6
  v1 : Ix6
  v2 : Ix6
  v3 : Ix6

/-- Dimension-4 rigidity certificate on `F_2^6` (`m = 4`, `n = 6`, `8` odd-dot `4×4` Pfaffian tuples). -/
structure CertL2 where
  p0 : Pair6
  p1 : Pair6
  p2 : Pair6
  p3 : Pair6
  invLin : Nat
  u0 : Bool
  u1 : Bool
  u2 : Bool
  u3 : Bool
  piv : Ix4
  t0 : Quad4Ix6
  t1 : Quad4Ix6
  t2 : Quad4Ix6
  t3 : Quad4Ix6
  t4 : Quad4Ix6
  t5 : Quad4Ix6
  t6 : Quad4Ix6
  t7 : Quad4Ix6

/-- Dimension-3 rigidity certificate on `F_2^5` (`m = 3`, `n = 5`, `4` odd-dot `4×4` Pfaffian tuples). -/
structure CertL3 where
  p0 : Pair5
  p1 : Pair5
  p2 : Pair5
  invLin : Nat
  u0 : Bool
  u1 : Bool
  u2 : Bool
  piv : Ix3
  t0 : Quad4Ix5
  t1 : Quad4Ix5
  t2 : Quad4Ix5
  t3 : Quad4Ix5

/-! ## Section 1: All `255` Nonzero Mask Orbit Mappings (`Aut(MM_2x2)`) -/

def orbitMapTree_c0 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (none))
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i2, Ix6.i2, Ix6.i0, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i2, Ix6.i0, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i2, Ix6.i1, Ix6.i0, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i0, Ix6.i2, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i4, Ix6.i2, Ix6.i0, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i1, Ix6.i0, Ix6.i0, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i1, Ix6.i0, Ix6.i1, Ix6.i0, false⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i0, Ix6.i0, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i1, Ix6.i0, Ix6.i2, Ix6.i0, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i4, Ix6.i0, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i1, Ix6.i0, Ix6.i3, Ix6.i0, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i0, Ix6.i1, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i1, Ix6.i0, Ix6.i4, Ix6.i0, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i1, Ix6.i0, Ix6.i5, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i4, Ix6.i1, Ix6.i0, false⟩)))))

def orbitMapTree_c1 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i2, Ix6.i2, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i2, Ix6.i2, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i2, Ix6.i0, Ix6.i2, true⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i3, Ix6.i2, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i2, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i2, Ix6.i3, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i2, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i3, Ix6.i2, false⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i0, Ix6.i2, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i2, Ix6.i2, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i2, Ix6.i0, Ix6.i3, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i3, Ix6.i2, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i3, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i2, Ix6.i2, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i3, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i4, Ix6.i3, true⟩)))))

def orbitMapTree_c2 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i0, Ix6.i2, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i2, Ix6.i2, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i0, Ix6.i0, Ix6.i2, true⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i4, Ix6.i2, true⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i2, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i2, Ix6.i3, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i2, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i3, Ix6.i0, false⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i0, Ix6.i0, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i2, Ix6.i0, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i0, Ix6.i0, Ix6.i3, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i3, Ix6.i0, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i3, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i2, Ix6.i0, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i3, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i4, Ix6.i3, true⟩)))))

def orbitMapTree_c3 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i4, Ix6.i2, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i2, Ix6.i3, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i2, Ix6.i2, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i3, Ix6.i3, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i2, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i4, Ix6.i2, Ix6.i3, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i2, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i3, Ix6.i3, false⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i0, Ix6.i2, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i2, Ix6.i3, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i4, Ix6.i0, Ix6.i3, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i3, Ix6.i3, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i3, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i2, Ix6.i3, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i3, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i4, Ix6.i3, Ix6.i3, false⟩)))))

def orbitMapTree_c4 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i2, Ix6.i0, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i2, Ix6.i0, Ix6.i2, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i0, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i1, Ix6.i2, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i0, Ix6.i0, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i2, Ix6.i2, Ix6.i3, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i0, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i1, Ix6.i2, false⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i0, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i0, Ix6.i2, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i0, Ix6.i3, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i1, Ix6.i2, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i1, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i1, Ix6.i2, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i0, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i5, Ix6.i3, true⟩)))))

def orbitMapTree_c5 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i2, Ix6.i1, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i3, Ix6.i2, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i1, Ix6.i2, true⟩))
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i2, Ix6.i4, Ix6.i2, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i4, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i3, Ix6.i3, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i5, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i4, Ix6.i2, false⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i5, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i4, Ix6.i2, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i1, Ix6.i3, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i5, Ix6.i2, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i0, Ix6.i4, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i4, Ix6.i2, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i5, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i2, Ix6.i4, Ix6.i3, true⟩)))))

def orbitMapTree_c6 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i1, Ix6.i0, Ix6.i0, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i2, Ix6.i2, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i0, Ix6.i2, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i5, Ix6.i2, true⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i2, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i2, Ix6.i3, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i0, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i0, Ix6.i5, true⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i0, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i0, Ix6.i2, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i0, Ix6.i3, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i0, Ix6.i4, true⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i5, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i0, Ix6.i3, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i0, Ix6.i1, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i5, Ix6.i3, true⟩)))))

def orbitMapTree_c7 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i1, Ix6.i0, Ix6.i1, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i3, Ix6.i2, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i1, Ix6.i2, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i4, Ix6.i2, true⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i3, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i3, Ix6.i3, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i0, Ix6.i5, false⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i1, Ix6.i3, false⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i1, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i1, Ix6.i4, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i1, Ix6.i3, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i1, Ix6.i2, true⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i4, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i1, Ix6.i5, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i1, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i4, Ix6.i3, true⟩)))))

def orbitMapTree_c8 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i0, Ix6.i0, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i0, Ix6.i2, Ix6.i2, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i0, Ix6.i2, true⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i5, Ix6.i2, true⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i0, Ix6.i0, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i0, Ix6.i2, Ix6.i3, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i0, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i1, Ix6.i0, false⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i0, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i0, Ix6.i0, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i0, Ix6.i3, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i1, Ix6.i0, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i1, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i1, Ix6.i0, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i0, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i5, Ix6.i3, true⟩)))))

def orbitMapTree_c9 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i1, Ix6.i0, Ix6.i2, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i2, Ix6.i2, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i0, Ix6.i2, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i4, Ix6.i2, true⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i2, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i2, Ix6.i3, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i0, Ix6.i2, false⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i1, Ix6.i4, false⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i0, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i2, Ix6.i0, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i0, Ix6.i3, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i2, Ix6.i5, true⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i4, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i2, Ix6.i1, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i2, Ix6.i3, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i4, Ix6.i3, true⟩)))))

def orbitMapTree_c10 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i0, Ix6.i1, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i3, Ix6.i2, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i1, Ix6.i2, true⟩))
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i0, Ix6.i4, Ix6.i2, true⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i3, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i3, Ix6.i3, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i5, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i4, Ix6.i0, false⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i1, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i4, Ix6.i0, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i1, Ix6.i3, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i5, Ix6.i0, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i0, Ix6.i4, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i4, Ix6.i0, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i5, Ix6.i0, false⟩))
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i0, Ix6.i4, Ix6.i3, true⟩)))))

def orbitMapTree_c11 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i1, Ix6.i0, Ix6.i4, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i2, Ix6.i2, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i1, Ix6.i2, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i4, Ix6.i2, true⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i2, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i2, Ix6.i3, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i0, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i1, Ix6.i5, false⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i1, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i2, Ix6.i1, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i1, Ix6.i3, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i3, Ix6.i0, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i4, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i4, Ix6.i4, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i4, Ix6.i2, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i4, Ix6.i3, true⟩)))))

def orbitMapTree_c12 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i4, Ix6.i0, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i2, Ix6.i0, Ix6.i3, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i0, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i1, Ix6.i3, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i0, Ix6.i0, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i4, Ix6.i0, Ix6.i3, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i0, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i1, Ix6.i3, false⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i0, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i0, Ix6.i3, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i4, Ix6.i0, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i1, Ix6.i3, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i1, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i1, Ix6.i3, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i0, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i4, Ix6.i1, Ix6.i3, false⟩)))))

def orbitMapTree_c13 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i1, Ix6.i0, Ix6.i3, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i3, Ix6.i2, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i1, Ix6.i2, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i5, Ix6.i2, true⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i3, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i3, Ix6.i3, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i0, Ix6.i4, false⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i1, Ix6.i2, false⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i1, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i2, Ix6.i5, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i1, Ix6.i3, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i3, Ix6.i3, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i5, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i3, Ix6.i0, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i3, Ix6.i5, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i5, Ix6.i3, true⟩)))))

def orbitMapTree_c14 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i1, Ix6.i0, Ix6.i5, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i3, Ix6.i2, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i0, Ix6.i2, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i5, Ix6.i2, true⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i3, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i3, Ix6.i3, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i0, Ix6.i1, false⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i1, Ix6.i0, false⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i0, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i2, Ix6.i3, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i0, Ix6.i3, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i3, Ix6.i5, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i5, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i4, Ix6.i2, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i5, Ix6.i0, Ix6.i5, Ix6.i4, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i5, Ix6.i3, true⟩)))))

def orbitMapTree_c15 : BinTree (Option OrbitMapEntry) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i0, Ix6.i4, Ix6.i1, Ix6.i0, true⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i4, Ix6.i3, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i2, Ix6.i5, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i2, Ix6.i4, Ix6.i3, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i4, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i4, Ix6.i3, Ix6.i3, true⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i5, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i4, Ix6.i3, false⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i0, Ix6.i5, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i1, Ix6.i4, Ix6.i3, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i2, Ix6.i4, Ix6.i1, Ix6.i3, true⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i2, Ix6.i5, Ix6.i3, false⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i0, Ix6.i4, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i4, Ix6.i3, false⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨Ix6.i4, Ix6.i0, Ix6.i5, Ix6.i3, false⟩))
        (BinTree.leaf (some ⟨Ix6.i3, Ix6.i4, Ix6.i4, Ix6.i3, false⟩)))))

def orbitMapTree : BinTree (Option OrbitMapEntry) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (orbitMapTree_c0) (orbitMapTree_c1)) (BinTree.node (orbitMapTree_c2) (orbitMapTree_c3))) (BinTree.node (BinTree.node (orbitMapTree_c4) (orbitMapTree_c5)) (BinTree.node (orbitMapTree_c6) (orbitMapTree_c7)))) (BinTree.node (BinTree.node (BinTree.node (orbitMapTree_c8) (orbitMapTree_c9)) (BinTree.node (orbitMapTree_c10) (orbitMapTree_c11))) (BinTree.node (BinTree.node (orbitMapTree_c12) (orbitMapTree_c13)) (BinTree.node (orbitMapTree_c14) (orbitMapTree_c15))))

/-! ## Section 2: Orbit 1 (`rep = 6`) Dim-4 Rigidity Certificates (124/127) -/

def orbit1L2Tree_c0 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (none))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, 8580, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (none))
        (BinTree.leaf (none))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, 33825, true, false, true, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (none))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 16770, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 6180, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 18465, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 22564, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 33300, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 33364, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit1L2Tree_c1 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i5⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 9240, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i5⟩, 33810, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 42008, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18450, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16680, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18450, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16808, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 50050, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 13356, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 51219, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 62700, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 19475, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16700, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 19475, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16892, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit1L2Tree_c2 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33829, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))

def orbit1L2Tree_c3 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33833, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33353, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 33833, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33353, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33833, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33353, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 33837, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33353, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33837, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33353, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 33833, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33353, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33837, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33353, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 33837, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33353, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))

def orbit1L2Tree_c4 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18465, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18593, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18529, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18657, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))

def orbit1L2Tree_c5 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33953, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18465, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33953, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18593, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 34017, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18529, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 34017, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18657, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))

def orbit1L2Tree_c6 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33825, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18465, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18593, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18529, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18657, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))

def orbit1L2Tree_c7 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33953, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18465, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33953, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18593, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 34017, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18529, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 34017, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 18657, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))

def orbit1L2Tree : BinTree (Option CertL2) :=
  BinTree.node (BinTree.node (BinTree.node (orbit1L2Tree_c0) (orbit1L2Tree_c1)) (BinTree.node (orbit1L2Tree_c2) (orbit1L2Tree_c3))) (BinTree.node (BinTree.node (orbit1L2Tree_c4) (orbit1L2Tree_c5)) (BinTree.node (orbit1L2Tree_c6) (orbit1L2Tree_c7)))

/-! ## Section 3: Orbit 2 (`rep = 17`) Dim-4 Rigidity Certificates (124/127) -/

def orbit2L2Tree_c0 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (none))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 18465, false, false, false, true, Ix4.i3, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (none))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 33060, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i5⟩, 33810, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i4⟩, 18968, false, true, false, true, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 6180, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 6692, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i3⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i4⟩, 6180, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, 33189, false, true, false, true, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i4⟩, 6181, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i3⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i4⟩, 6180, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, 33189, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i4⟩, 6181, false, true, false, true, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))))

def orbit2L2Tree_c1 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i3, Ix6.i5⟩, 33300, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i3, Ix6.i4⟩, 49688, false, false, true, true, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 6210, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 7234, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i3, Ix6.i5⟩, 34324, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i3, Ix6.i4⟩, 51736, false, true, true, true, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 6214, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 7238, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i3⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i3⟩, 49444, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 6210, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 7234, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i3⟩, 33124, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i3⟩, 49508, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 6214, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 7238, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit2L2Tree_c2 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (none))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (none))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 33061, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))))

def orbit2L2Tree_c3 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 33061, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit2L2Tree_c4 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6180, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i3⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6180, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6308, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i3⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6308, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))))

def orbit2L2Tree_c5 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6180, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i3⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6180, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6308, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i3⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6308, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6210, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit2L2Tree_c6 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i4⟩, 33076, false, false, true, true, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i3, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i3, Ix6.i4, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6196, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i3⟩, 33076, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6196, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i4⟩, 33076, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6324, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i3, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i3⟩, 33076, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6324, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))

def orbit2L2Tree_c7 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i4⟩, 33076, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, false, true, true, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6196, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i3⟩, 33076, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6196, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i4⟩, 33076, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6324, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i3, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i2, Ix6.i3⟩, 33076, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6324, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 6211, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit2L2Tree : BinTree (Option CertL2) :=
  BinTree.node (BinTree.node (BinTree.node (orbit2L2Tree_c0) (orbit2L2Tree_c1)) (BinTree.node (orbit2L2Tree_c2) (orbit2L2Tree_c3))) (BinTree.node (BinTree.node (orbit2L2Tree_c4) (orbit2L2Tree_c5)) (BinTree.node (orbit2L2Tree_c6) (orbit2L2Tree_c7)))

/-! ## Section 4: Orbit 3 (`rep = 18`) Dim-4 Rigidity Certificates (124/127) -/

def orbit3L2Tree_c0 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (none))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, 33300, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (none))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 33060, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i5⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, 42372, false, true, false, true, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 18465, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 23076, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i5⟩, 33953, false, true, false, true, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i5⟩, 33953, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, 33825, false, true, false, true, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))

def orbit3L2Tree_c1 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i3, Ix6.i5⟩, 33345, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i5⟩, 9345, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i3, Ix6.i4⟩, 50050, false, false, true, true, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 13506, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i3, Ix6.i5⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i5⟩, 42113, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i3, Ix6.i4⟩, 51249, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 62670, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33825, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 17025, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 50225, false, true, true, true, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 17345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 19073, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 50225, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 20417, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))))

def orbit3L2Tree_c2 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (none)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (none))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33061, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33061, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 33061, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33061, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33061, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩)))))

def orbit3L2Tree_c3 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33061, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33061, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 33061, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33061, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33061, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))))

def orbit3L2Tree_c4 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33825, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i3, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33889, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i3, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33953, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 34017, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩)))))

def orbit3L2Tree_c5 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33825, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i3, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33889, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i3, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33953, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 34017, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))))

def orbit3L2Tree_c6 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, false, true, true, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i3, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33825, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33889, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i3, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33953, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 34017, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit3L2Tree_c7 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33825, false, false, true, true, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i3, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33889, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33953, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 17281, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 34017, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, 18305, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))))

def orbit3L2Tree : BinTree (Option CertL2) :=
  BinTree.node (BinTree.node (BinTree.node (orbit3L2Tree_c0) (orbit3L2Tree_c1)) (BinTree.node (orbit3L2Tree_c2) (orbit3L2Tree_c3))) (BinTree.node (BinTree.node (orbit3L2Tree_c4) (orbit3L2Tree_c5)) (BinTree.node (orbit3L2Tree_c6) (orbit3L2Tree_c7)))

/-! ## Section 5: Orbit 4 (`rep = 22`) Dim-4 Rigidity Certificates (127/127) -/

def orbit4L2Tree_c0 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (none))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, 33300, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 18465, false, false, false, true, Ix4.i3, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 34084, false, false, false, true, Ix4.i3, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i5⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, 42372, false, true, false, true, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 16770, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 6692, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i5⟩, 33953, false, true, false, true, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i5⟩, 33953, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, 33825, true, false, true, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))

def orbit4L2Tree_c1 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i3, Ix6.i5⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i5⟩, 9353, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i3, Ix6.i4⟩, 51250, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 62658, true, false, true, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i3, Ix6.i5⟩, 33827, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i5⟩, 42121, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i3, Ix6.i4⟩, 50050, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 13518, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 17033, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 50226, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 20429, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33827, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 19081, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 50225, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 17357, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit4L2Tree_c2 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))))

def orbit4L2Tree_c3 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit4L2Tree_c4 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33953, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 34017, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))))

def orbit4L2Tree_c5 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33953, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 34017, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit4L2Tree_c6 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33825, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33953, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 34017, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))

def orbit4L2Tree_c7 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33889, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 33953, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18482, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 33889, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, 34017, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 18550, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit4L2Tree : BinTree (Option CertL2) :=
  BinTree.node (BinTree.node (BinTree.node (orbit4L2Tree_c0) (orbit4L2Tree_c1)) (BinTree.node (orbit4L2Tree_c2) (orbit4L2Tree_c3))) (BinTree.node (BinTree.node (orbit4L2Tree_c4) (orbit4L2Tree_c5)) (BinTree.node (orbit4L2Tree_c6) (orbit4L2Tree_c7)))

/-! ## Section 6: Orbit 5 (`rep = 102`) Dim-4 Rigidity Certificates (127/127) -/

def orbit5L2Tree_c0 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (none))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i4⟩, 33345, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i4⟩, 33825, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 33347, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i5⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, 43073, true, false, true, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i4⟩, 33833, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, 41547, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, 33302, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i5⟩, 33957, true, false, true, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, 33302, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 35885, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, 33302, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i5⟩, 33957, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, 33302, true, false, true, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))

def orbit5L2Tree_c1 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 33810, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33060, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 34084, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33349, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33300, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33364, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 33829, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i2, Ix6.i4⟩, 33349, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit5L2Tree_c2 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, ⟨Ix6.i3, Ix6.i5⟩, 33345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 9345, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 18578, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i3, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, 13442, true, false, true, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i3, Ix6.i5⟩, 33810, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i5⟩, 42113, false, false, true, false, Ix4.i2, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 18450, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, 46218, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 36050, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 25223, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 19666, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, 29830, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 33874, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i3⟩, 60047, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 18450, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, 62606, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit5L2Tree_c3 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 35890, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, 9347, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 18587, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i3, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 13490, true, true, true, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 35859, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, 42123, false, true, true, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 19475, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 46129, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 36063, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, 25735, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i3⟩, 19679, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 29942, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 33879, false, true, false, false, Ix4.i1, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, 58511, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2⟩, ⟨Ix6.i2, Ix6.i4⟩, 19475, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i2⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i1, Ix6.i2⟩, 62577, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))

def orbit5L2Tree_c4 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i5⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 51233, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16834, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 35873, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 51233, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16834, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i5⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 51361, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16838, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 36065, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 51361, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16838, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit5L2Tree_c5 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i5⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 51233, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16834, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 35873, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 51233, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16834, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i5⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 51361, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16838, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 36065, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 51361, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16838, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit5L2Tree_c6 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i5⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 51233, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16834, true, false, true, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 35873, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, false, false, true, false, Ix4.i2, ⟨Ix6.i1, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 51233, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16834, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i5⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 51361, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16838, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 36065, true, true, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 51361, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i2, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16838, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit5L2Tree_c7 : BinTree (Option CertL2) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i5⟩, 33825, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 51233, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16834, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 35873, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16770, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 51233, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16834, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i5⟩, 33889, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 51361, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16838, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i3⟩, 36065, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16774, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i5⟩, ⟨Ix6.i1, Ix6.i3⟩, ⟨Ix6.i2, Ix6.i4⟩, 51361, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i4, Ix6.i5⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix6.i0, Ix6.i1⟩, ⟨Ix6.i0, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i4⟩, ⟨Ix6.i1, Ix6.i3⟩, 16838, true, false, false, false, Ix4.i0, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i3, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i3⟩, ⟨Ix6.i0, Ix6.i1, Ix6.i2, Ix6.i4⟩⟩)))))

def orbit5L2Tree : BinTree (Option CertL2) :=
  BinTree.node (BinTree.node (BinTree.node (orbit5L2Tree_c0) (orbit5L2Tree_c1)) (BinTree.node (orbit5L2Tree_c2) (orbit5L2Tree_c3))) (BinTree.node (BinTree.node (orbit5L2Tree_c4) (orbit5L2Tree_c5)) (BinTree.node (orbit5L2Tree_c6) (orbit5L2Tree_c7)))

/-! ## Section 7: Orbit 3 `2×3` Minors `L3` Rigidity Certificates (63/63) -/

def orbit3L3Tree_c0 : BinTree (Option CertL3) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (none))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i3⟩, 266, false, false, true, Ix3.i2, ⟨Ix5.i1, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i2⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i3⟩, 266, false, false, true, Ix3.i2, ⟨Ix5.i1, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i3⟩, 266, false, false, true, Ix3.i2, ⟨Ix5.i1, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i2⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i2, Ix5.i4⟩, 266, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i4⟩, 354, true, false, true, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i2⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i3⟩, 266, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i3⟩, 330, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, ⟨Ix5.i2, Ix5.i3⟩, 273, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i2⟩, 161, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i4⟩, 298, true, false, true, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, 266, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i2⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i2, Ix5.i3⟩, 266, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i2⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, 266, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i4⟩, 298, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, 266, true, false, true, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩)))))

def orbit3L3Tree_c1 : BinTree (Option CertL3) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i4⟩, ⟨Ix5.i3, Ix5.i4⟩, 266, false, true, false, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i2⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i4⟩, 84, false, true, false, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 305, false, true, true, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i2⟩, ⟨Ix5.i0, Ix5.i3⟩, 161, false, true, false, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i2⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i3, Ix5.i4⟩, 273, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i2⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i4⟩, 340, false, true, false, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 305, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i2⟩, ⟨Ix5.i0, Ix5.i3⟩, 165, true, true, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i2, Ix5.i3, Ix5.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, ⟨Ix5.i2, Ix5.i3⟩, 281, true, true, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i2⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 204, true, true, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 311, true, true, true, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i2⟩, ⟨Ix5.i0, Ix5.i3⟩, 163, true, true, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i2, Ix5.i3, Ix5.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i2⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i2, Ix5.i3⟩, 275, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i2⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 492, true, true, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 311, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i2⟩, ⟨Ix5.i0, Ix5.i3⟩, 167, false, true, false, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩)))))

def orbit3L3Tree_c2 : BinTree (Option CertL3) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i2, Ix5.i4⟩, 266, false, true, false, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 417, false, true, true, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i3⟩, 266, false, true, false, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 417, false, true, false, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i2, Ix5.i3⟩, 266, true, true, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 423, true, true, true, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i3⟩, 266, true, true, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 423, true, true, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i2, Ix5.i3, Ix5.i4⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i2, Ix5.i4⟩, 266, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 417, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i3⟩, 298, false, true, false, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 417, true, true, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i2, Ix5.i3, Ix5.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i2, Ix5.i3⟩, 266, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 423, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i3⟩, 298, true, true, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 423, false, true, false, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩)))))

def orbit3L3Tree_c3 : BinTree (Option CertL3) :=
  BinTree.node
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i2, Ix5.i4⟩, 266, false, true, false, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 417, false, true, false, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i3⟩, 266, false, true, false, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 417, false, true, true, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i2, Ix5.i3⟩, 266, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 423, false, true, false, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i3⟩, 266, true, true, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 423, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩)))))
  (BinTree.node
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i2, Ix5.i4⟩, 266, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 417, true, true, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i2, Ix5.i3, Ix5.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i3⟩, 298, false, true, false, Ix3.i1, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 417, true, false, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩⟩))))
    (BinTree.node
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i2, Ix5.i3⟩, 266, true, true, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 423, true, true, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i2, Ix5.i3, Ix5.i4⟩⟩)))
      (BinTree.node
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i4⟩, ⟨Ix5.i1, Ix5.i3⟩, 298, true, true, false, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩))
        (BinTree.leaf (some ⟨⟨Ix5.i0, Ix5.i1⟩, ⟨Ix5.i0, Ix5.i3⟩, ⟨Ix5.i1, Ix5.i2⟩, 423, true, true, true, Ix3.i0, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩, ⟨Ix5.i0, Ix5.i2, Ix5.i3, Ix5.i4⟩, ⟨Ix5.i0, Ix5.i1, Ix5.i2, Ix5.i3⟩⟩)))))

def orbit3L3Tree : BinTree (Option CertL3) :=
  BinTree.node (BinTree.node (orbit3L3Tree_c0) (orbit3L3Tree_c1)) (BinTree.node (orbit3L3Tree_c2) (orbit3L3Tree_c3))

end QuadraticRigidity.MM2x2CertData
