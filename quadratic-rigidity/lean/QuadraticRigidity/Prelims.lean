/-!
# Finite Bitstring, Pigeonhole, and `F_2` Linear-Algebra Preliminaries

Self-contained core Lean 4 (`Init`-only, zero Mathlib, zero `sorry`,
zero `native_decide`, zero custom axioms) foundations for arbitrary-depth
Boolean circuit complexity and `F_2` rank factorizations.
-/

namespace QuadraticRigidity.Prelims

/-! ## Section 1: Fixed-Length Bitstrings and Bit-Packing Bijections -/

/-- A fixed-length bitstring of `n` bits. -/
abbrev BitString (n : Nat) : Type := Fin n → Bool

/-- Extract bit `idx` (0-indexed from LSB) of a natural number `x`. -/
def bitAt (x idx : Nat) : Bool :=
  (x / 2 ^ idx) % 2 == 1

theorem bitAt_zero (x : Nat) : bitAt x 0 = (x % 2 == 1) := by
  simp [bitAt]

theorem bitAt_succ (x idx : Nat) : bitAt x (idx + 1) = bitAt (x / 2) idx := by
  unfold bitAt
  have hpow : 2 ^ (idx + 1) = 2 * 2 ^ idx := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, ← Nat.div_div_eq_div_mul]

/-- Encode an `n`-bit string as an element of `Fin (2 ^ n)`. -/
def encodeBits : {n : Nat} → BitString n → Fin (2 ^ n)
  | 0, _ => ⟨0, by simp⟩
  | n + 1, s =>
    let tail : BitString n := fun i => s ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    let rest := encodeBits tail
    let bit : Nat := if s ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0
    ⟨bit + 2 * rest.val, by
      have hr := rest.isLt
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hbit : bit ≤ 1 := by
        dsimp only [bit]
        cases s ⟨0, Nat.zero_lt_succ n⟩ <;> simp
      omega⟩

/-- Decode an element of `Fin (2 ^ n)` into an `n`-bit string. -/
def decodeBits : {n : Nat} → Fin (2 ^ n) → BitString n
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, k => fun i =>
    match i with
    | ⟨0, _⟩ => bitAt k.val 0
    | ⟨j + 1, hj⟩ =>
      have hk : k.val / 2 < 2 ^ n := by
        have hlt := k.isLt
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      decodeBits (n := n) ⟨k.val / 2, hk⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem bitAt_encodeBits : ∀ {n : Nat} (s : BitString n) (i : Fin n),
    bitAt (encodeBits s).val i.val = s i
  | 0, _, i => Fin.elim0 i
  | n + 1, s, ⟨0, _⟩ => by
    simp only [encodeBits, bitAt_zero]
    cases s ⟨0, Nat.zero_lt_succ n⟩ <;> simp
  | n + 1, s, ⟨j + 1, hj⟩ => by
    simp only [encodeBits]
    rw [bitAt_succ]
    let tail : BitString n := fun i => s ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hdiv : ((if s ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + 2 * (encodeBits tail).val) / 2 =
        (encodeBits tail).val := by
      cases s ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega
    change bitAt (((if s ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + 2 * (encodeBits tail).val) / 2) j =
      tail ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    rw [hdiv]
    exact bitAt_encodeBits tail ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem decodeBits_eq_bitAt : ∀ {n : Nat} (k : Fin (2 ^ n)) (i : Fin n),
    decodeBits k i = bitAt k.val i.val
  | 0, _, i => Fin.elim0 i
  | n + 1, k, ⟨0, _⟩ => rfl
  | n + 1, k, ⟨j + 1, hj⟩ => by
    simp only [decodeBits]
    rw [decodeBits_eq_bitAt, ← bitAt_succ]

theorem decodeBits_encodeBits {n : Nat} (s : BitString n) :
    decodeBits (encodeBits s) = s := by
  funext i
  rw [decodeBits_eq_bitAt, bitAt_encodeBits]

theorem encodeBits_decodeBits : ∀ {n : Nat} (k : Fin (2 ^ n)),
    encodeBits (decodeBits k) = k
  | 0, k => by
    apply Fin.ext
    have hk := k.isLt
    simp at hk
    omega
  | n + 1, k => by
    apply Fin.ext
    simp only [encodeBits]
    have hlt := k.isLt
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hk2 : k.val / 2 < 2 ^ n := by omega
    have htail : (fun i : Fin n => decodeBits k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
        decodeBits (n := n) ⟨k.val / 2, hk2⟩ := rfl
    rw [htail, encodeBits_decodeBits (n := n) ⟨k.val / 2, hk2⟩]
    simp only [decodeBits, bitAt_zero]
    have hmod : (if (k.val % 2 == 1) = true then 1 else 0) = k.val % 2 := by
      have h01 : k.val % 2 = 0 ∨ k.val % 2 = 1 := by omega
      rcases h01 with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hmod]
    omega

theorem encodeBits_bitAt {n : Nat} (k : Fin (2 ^ n)) :
    encodeBits (fun i : Fin n => bitAt k.val i.val) = k := by
  have hfun : (fun i : Fin n => bitAt k.val i.val) = decodeBits k := by
    funext i
    exact (decodeBits_eq_bitAt k i).symm
  rw [hfun]
  exact encodeBits_decodeBits k

theorem fin_pow2_eq_of_bitAt_eq {n : Nat} {x y : Fin (2 ^ n)}
    (h : ∀ i : Fin n, bitAt x.val i.val = bitAt y.val i.val) : x = y := by
  rw [← encodeBits_bitAt x, ← encodeBits_bitAt y]
  congr 1
  funext i
  exact h i

theorem encodeBits_injective {n : Nat} {s1 s2 : BitString n}
    (h : encodeBits s1 = encodeBits s2) : s1 = s2 := by
  have h1 := decodeBits_encodeBits s1
  have h2 := decodeBits_encodeBits s2
  rw [h] at h1
  exact h1.symm.trans h2

/-! ## Section 2: Constructive Finite Pigeonhole Collision Bound -/

/-- Constructively search `Fin n` for an index satisfying a Boolean predicate. -/
def findFin : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, p =>
    if p ⟨n, Nat.lt_succ_self n⟩ then
      some ⟨n, Nat.lt_succ_self n⟩
    else
      match findFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
      | some i => some ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      | none => none

theorem findFin_some : ∀ {n : Nat} {p : Fin n → Bool} {i : Fin n},
    findFin n p = some i → p i = true
  | 0, _, _, h => by cases h
  | n + 1, p, i, h => by
    simp only [findFin] at h
    split at h
    · rename_i hlast
      cases h
      exact hlast
    · rename_i hnotlast
      cases hrec : findFin n (fun j => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) with
      | none =>
        rw [hrec] at h
        cases h
      | some j =>
        rw [hrec] at h
        cases h
        exact findFin_some (n := n) hrec

theorem findFin_none : ∀ {n : Nat} {p : Fin n → Bool},
    findFin n p = none → ∀ i : Fin n, p i = false
  | 0, _, _, i => Fin.elim0 i
  | n + 1, p, h, i => by
    simp only [findFin] at h
    split at h
    · cases h
    · rename_i hnotlast
      cases hrec : findFin n (fun j => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) with
      | some j =>
        rw [hrec] at h
        cases h
      | none =>
        by_cases hi : i.val < n
        · exact findFin_none (n := n) hrec ⟨i.val, hi⟩
        · have hval : i.val = n := by
            have hlt := i.isLt
            omega
          have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hval
          rw [heq]
          cases hp : p ⟨n, Nat.lt_succ_self n⟩
          · rfl
          · exact absurd hp hnotlast

/-- Collapse `Fin (k + 1) \ {t}` injectively into `Fin k`. -/
def punchHole {k : Nat} (t v : Fin (k + 1)) (h : v ≠ t) : Fin k :=
  if hv : v.val < t.val then
    ⟨v.val, by omega⟩
  else
    ⟨v.val - 1, by
      have hne : v.val ≠ t.val := fun heq => h (Fin.ext heq)
      omega⟩

theorem punchHole_injective {k : Nat} {t v1 v2 : Fin (k + 1)}
    (h1 : v1 ≠ t) (h2 : v2 ≠ t)
    (heq : punchHole t v1 h1 = punchHole t v2 h2) : v1 = v2 := by
  have hval : (punchHole t v1 h1).val = (punchHole t v2 h2).val := congrArg Fin.val heq
  unfold punchHole at hval
  have hne1 : v1.val ≠ t.val := fun e => h1 (Fin.ext e)
  have hne2 : v2.val ≠ t.val := fun e => h2 (Fin.ext e)
  by_cases hv1 : v1.val < t.val <;> by_cases hv2 : v2.val < t.val
  · simp only [hv1, hv2, ↓reduceDIte] at hval
    exact Fin.ext hval
  · simp only [hv1, hv2, ↓reduceDIte] at hval
    omega
  · simp only [hv1, hv2, ↓reduceDIte] at hval
    omega
  · simp only [hv1, hv2, ↓reduceDIte] at hval
    exact Fin.ext (by omega)

/-- Every map from `Fin M` to a strictly smaller finite code space `Fin K` (`K < M`)
    maps two distinct inputs to the same codeword. -/
theorem pigeonhole_compression_collision : ∀ {K M : Nat}, K < M →
    ∀ c : Fin M → Fin K, ∃ x y : Fin M, x ≠ y ∧ c x = c y
  | 0, M, hKM, c =>
    absurd (c ⟨0, hKM⟩).isLt (Nat.not_lt_zero _)
  | k + 1, M, hKM, c => by
    have hm : k < M - 1 := by omega
    let last : Fin M := ⟨M - 1, by omega⟩
    let t : Fin (k + 1) := c last
    let check : Fin (M - 1) → Bool := fun i =>
      decide (c ⟨i.val, by omega⟩ = t)
    cases hfind : findFin (M - 1) check with
    | some i =>
      have htrue := findFin_some hfind
      have hceq : c ⟨i.val, by omega⟩ = c last := of_decide_eq_true htrue
      refine ⟨⟨i.val, by omega⟩, last, ?_, hceq⟩
      intro heq
      have hval : i.val = M - 1 := congrArg Fin.val heq
      have hi := i.isLt
      omega
    | none =>
      have hnone : ∀ i : Fin (M - 1), c ⟨i.val, by omega⟩ ≠ t := by
        intro i heq
        have hf := findFin_none hfind i
        have ht : check i = true := decide_eq_true heq
        rw [ht] at hf
        cases hf
      let c' : Fin (M - 1) → Fin k := fun i =>
        punchHole t (c ⟨i.val, by omega⟩) (hnone i)
      obtain ⟨i, j, hne, hce⟩ := pigeonhole_compression_collision hm c'
      have horig : c ⟨i.val, by omega⟩ = c ⟨j.val, by omega⟩ :=
        punchHole_injective (hnone i) (hnone j) hce
      refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ?_, horig⟩
      intro heq
      simp only [Fin.mk.injEq] at heq
      exact hne (Fin.ext heq)

/-! ## Section 3: Finite Natural-Number Sums and Permutations -/

/-- Exact finite sum `∑_{i < M} f i` over `Nat`. -/
def finSum : (M : Nat) → (Fin M → Nat) → Nat
  | 0, _ => 0
  | M + 1, f => finSum M (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨M, Nat.lt_succ_self M⟩

theorem finSum_congr : ∀ {M : Nat} {f g : Fin M → Nat},
    (∀ i, f i = g i) → finSum M f = finSum M g
  | 0, _, _, _ => rfl
  | M + 1, f, g, h => by
    simp only [finSum]
    rw [finSum_congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
      h ⟨M, Nat.lt_succ_self M⟩]

theorem finSum_add : ∀ {M : Nat} (f g : Fin M → Nat),
    finSum M (fun i => f i + g i) = finSum M f + finSum M g
  | 0, _, _ => rfl
  | M + 1, f, g => by
    simp only [finSum]
    rw [finSum_add (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

theorem finSum_const : ∀ (M c : Nat), finSum M (fun _ => c) = M * c
  | 0, _ => by simp [finSum]
  | M + 1, c => by
    simp only [finSum]
    rw [finSum_const M c, Nat.succ_mul]

/-- Updating a single coordinate of `f` at index `k` shifts `finSum` by `f' k - f k`. -/
theorem finSum_update : ∀ {M : Nat} {f f' : Fin M → Nat} (k : Fin M),
    (∀ i : Fin M, i ≠ k → f' i = f i) →
    finSum M f' + f k = finSum M f + f' k
  | 0, _, _, k, _ => Fin.elim0 k
  | M + 1, f, f', k, hagree => by
    simp only [finSum]
    by_cases hk : k.val < M
    · have hlast_ne : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) ≠ k := by
        intro heq
        have hval : M = k.val := congrArg Fin.val heq
        omega
      have hlast : f' ⟨M, Nat.lt_succ_self M⟩ = f ⟨M, Nat.lt_succ_self M⟩ :=
        hagree _ hlast_ne
      have hih := finSum_update (M := M)
        (f := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (f' := fun i => f' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        ⟨k.val, hk⟩
        (fun i hi => by
          apply hagree
          intro heq
          have hval : i.val = k.val := congrArg Fin.val heq
          exact hi (Fin.ext hval))
      dsimp only at hih
      have hk_eq : (⟨k.val, Nat.lt_succ_of_lt hk⟩ : Fin (M + 1)) = k := Fin.ext rfl
      rw [hk_eq] at hih
      rw [hlast]
      omega
    · have hkv : k.val = M := by
        have hlt := k.isLt
        omega
      have hk_eq : k = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hkv
      have hpref : finSum M (fun i => f' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          finSum M (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply finSum_congr
        intro i
        apply hagree
        intro heq
        have hval : i.val = k.val := congrArg Fin.val heq
        omega
      rw [hpref, hk_eq]
      omega

/-- Transposition on `Fin M` swapping `a` and `b`. -/
def swapFin {M : Nat} (a b i : Fin M) : Fin M :=
  if i = a then b else if i = b then a else i

theorem swapFin_involutive {M : Nat} (a b i : Fin M) :
    swapFin a b (swapFin a b i) = i := by
  unfold swapFin
  by_cases hia : i = a
  · subst hia
    by_cases hba : b = i
    · simp [hba]
    · simp [hba]
  · by_cases hib : i = b
    · subst hib
      simp [hia]
    · simp [hia, hib]

theorem finSum_swap {M : Nat} (a b : Fin M) (f : Fin M → Nat) :
    finSum M (fun i => f (swapFin a b i)) = finSum M f := by
  by_cases hab : a = b
  · subst hab
    apply finSum_congr
    intro i
    unfold swapFin
    by_cases hia : i = a
    · simp [hia]
    · simp [hia]
  · let f1 : Fin M → Nat := fun i => if i = a then f b else f i
    let f2 : Fin M → Nat := fun i => f (swapFin a b i)
    have h1 : finSum M f1 + f a = finSum M f + f1 a :=
      finSum_update a (fun i hi => by simp [f1, hi])
    have h2 : finSum M f2 + f1 b = finSum M f1 + f2 b :=
      finSum_update b (fun i hi => by
        simp only [f1, f2, swapFin]
        by_cases hia : i = a
        · simp [hia]
        · simp [hia, hi])
    have hf1a : f1 a = f b := by simp [f1]
    have hf1b : f1 b = f b := by
      dsimp only [f1]
      split <;> rfl
    have hf2b : f2 b = f a := by simp [f2, swapFin, Ne.symm hab]
    rw [hf1a] at h1
    rw [hf1b, hf2b] at h2
    change finSum M f2 = finSum M f
    omega

/-- A bijection (permutation) on `Fin M`. -/
structure FinPerm (M : Nat) where
  toFun : Fin M → Fin M
  invFun : Fin M → Fin M
  left_inv : ∀ i : Fin M, invFun (toFun i) = i
  right_inv : ∀ i : Fin M, toFun (invFun i) = i

def FinPerm.swap {M : Nat} (a b : Fin M) : FinPerm M where
  toFun := swapFin a b
  invFun := swapFin a b
  left_inv := swapFin_involutive a b
  right_inv := swapFin_involutive a b

def FinPerm.comp {M : Nat} (π1 π2 : FinPerm M) : FinPerm M where
  toFun := fun i => π1.toFun (π2.toFun i)
  invFun := fun i => π2.invFun (π1.invFun i)
  left_inv := fun i => by rw [π1.left_inv, π2.left_inv]
  right_inv := fun i => by rw [π2.right_inv, π1.right_inv]

/-- Every permutation of `Fin M` preserves every finite sum `∑_{i < M} g (π i) = ∑_{i < M} g i`. -/
theorem finSum_perm_eq : ∀ {M : Nat} (π : FinPerm M) (g : Fin M → Nat),
    finSum M (fun i => g (π.toFun i)) = finSum M g
  | 0, _, _ => rfl
  | M + 1, π, g => by
    let last : Fin (M + 1) := ⟨M, Nat.lt_succ_self M⟩
    let p : Fin (M + 1) := π.invFun last
    let π' : FinPerm (M + 1) := π.comp (FinPerm.swap p last)
    have hswap : finSum (M + 1) (fun i => g (π'.toFun i)) =
        finSum (M + 1) (fun i => g (π.toFun i)) :=
      finSum_swap p last (fun i => g (π.toFun i))
    have hfix_to : π'.toFun last = last := by
      change π.toFun (swapFin p last last) = last
      have hsw : swapFin p last last = p := by
        unfold swapFin
        by_cases hlp : last = p
        · simp [hlp]
        · simp [hlp]
      rw [hsw]
      exact π.right_inv last
    have hfix_inv : π'.invFun last = last := by
      have h := congrArg π'.invFun hfix_to
      rw [π'.left_inv] at h
      exact h.symm
    have hto_lt : ∀ i : Fin M, (π'.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < M := by
      intro i
      have hlt := (π'.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
      have hne : (π'.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ M := by
        intro heq_val
        have heq : π'.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = π'.toFun last := by
          rw [hfix_to]
          exact Fin.ext heq_val
        have hinv := congrArg π'.invFun heq
        rw [π'.left_inv, π'.left_inv] at hinv
        have hval : i.val = M := congrArg Fin.val hinv
        exact Nat.ne_of_lt i.isLt hval
      omega
    have hinv_lt : ∀ i : Fin M, (π'.invFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < M := by
      intro i
      have hlt := (π'.invFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
      have hne : (π'.invFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ M := by
        intro heq_val
        have heq : π'.invFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = π'.invFun last := by
          rw [hfix_inv]
          exact Fin.ext heq_val
        have hto := congrArg π'.toFun heq
        rw [π'.right_inv, π'.right_inv] at hto
        have hval : i.val = M := congrArg Fin.val hto
        exact Nat.ne_of_lt i.isLt hval
      omega
    let ρ : FinPerm M := {
      toFun := fun i => ⟨(π'.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hto_lt i⟩
      invFun := fun i => ⟨(π'.invFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hinv_lt i⟩
      left_inv := fun i => by
        apply Fin.ext
        change (π'.invFun ⟨(π'.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, _⟩).val = i.val
        have hfin : (⟨(π'.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val,
            Nat.lt_succ_of_lt (hto_lt i)⟩ : Fin (M + 1)) =
            π'.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := Fin.ext rfl
        rw [hfin, π'.left_inv]
      right_inv := fun i => by
        apply Fin.ext
        change (π'.toFun ⟨(π'.invFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, _⟩).val = i.val
        have hfin : (⟨(π'.invFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val,
            Nat.lt_succ_of_lt (hinv_lt i)⟩ : Fin (M + 1)) =
            π'.invFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := Fin.ext rfl
        rw [hfin, π'.right_inv]
    }
    rw [← hswap]
    simp only [finSum]
    have hpref : finSum M (fun i => g (π'.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
        finSum M (fun i => g ⟨(ρ.toFun i).val, Nat.lt_succ_of_lt (ρ.toFun i).isLt⟩) := by
      apply finSum_congr
      intro i
      rfl
    rw [hpref, hfix_to]
    rw [finSum_perm_eq ρ (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

/-! ## Section 4: Boolean `F_2` Algebra, Finite XOR Sums, and `F_2` Rank Factorizations -/

theorem bool_xor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

theorem bool_xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_xor_false (a : Bool) : xor a false = a := by
  cases a <;> rfl

theorem bool_false_xor (a : Bool) : xor false a = a := by
  cases a <;> rfl

theorem bool_and_xor_left (a b c : Bool) : (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_and_xor_right (a b c : Bool) : (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_and_assoc (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_xor_four_swap (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Exact finite XOR sum `⨁_{i < k} f i` over `F_2`. -/
def xorSum : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => false
  | k + 1, f =>
    xor (xorSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨k, Nat.lt_succ_self k⟩)

theorem xorSum_congr : ∀ {k : Nat} {f g : Fin k → Bool},
    (∀ i : Fin k, f i = g i) → xorSum k f = xorSum k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    simp only [xorSum]
    rw [xorSum_congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
      h ⟨k, Nat.lt_succ_self k⟩]

theorem xorSum_zero : ∀ k : Nat, xorSum k (fun _ => false) = false
  | 0 => rfl
  | k + 1 => by
    simp only [xorSum]
    rw [xorSum_zero k]
    rfl

theorem xorSum_xor : ∀ (k : Nat) (f g : Fin k → Bool),
    xorSum k (fun i => xor (f i) (g i)) = xor (xorSum k f) (xorSum k g)
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [xorSum]
    rw [xorSum_xor k
      (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    exact bool_xor_four_swap _ _ _ _

theorem xorSum_and_left : ∀ (k : Nat) (c : Bool) (f : Fin k → Bool),
    xorSum k (fun i => c && f i) = (c && xorSum k f)
  | 0, c, _ => by cases c <;> rfl
  | k + 1, c, f => by
    simp only [xorSum]
    rw [xorSum_and_left k c (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
      ← bool_and_xor_left]

theorem xorSum_and_right : ∀ (k : Nat) (f : Fin k → Bool) (c : Bool),
    xorSum k (fun i => f i && c) = (xorSum k f && c)
  | 0, _, c => by cases c <;> rfl
  | k + 1, f, c => by
    simp only [xorSum]
    rw [xorSum_and_right k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c,
      ← bool_and_xor_right]

theorem xorSum_append (a : Nat) : ∀ (b : Nat) (f : Fin (a + b) → Bool),
    xorSum (a + b) f =
      xor (xorSum a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
          (xorSum b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩))
  | 0, f => by
    change xorSum a f = xor (xorSum a (fun i => f ⟨i.val, i.isLt⟩)) false
    rw [bool_xor_false]
    apply xorSum_congr
    intro i
    rfl
  | b + 1, f => by
    change xor (xorSum (a + b) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
               (f ⟨a + b, Nat.lt_succ_self (a + b)⟩) =
           xor (xorSum a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (b + 1))⟩))
               (xor (xorSum b (fun j => f ⟨a + j.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.isLt) a⟩))
                    (f ⟨a + b, Nat.add_lt_add_left (Nat.lt_succ_self b) a⟩))
    rw [xorSum_append a b (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    rw [bool_xor_assoc]

theorem xorSum_single_true : ∀ {k : Nat} (p : Fin k) (v : Bool),
    xorSum k (fun i => if i = p then v else false) = v
  | 0, p, _ => Fin.elim0 p
  | k + 1, p, v => by
    simp only [xorSum]
    by_cases hp : p.val < k
    · have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ p := by
        intro heq
        have hval : k = p.val := congrArg Fin.val heq
        omega
      have hpref : xorSum k (fun i =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = p then v else false) =
          xorSum k (fun i => if i = ⟨p.val, hp⟩ then v else false) := by
        apply xorSum_congr
        intro i
        by_cases hi : i.val = p.val
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = p := Fin.ext hi
          have h2 : i = ⟨p.val, hp⟩ := Fin.ext hi
          rw [h1, h2]
          simp
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ p :=
            fun e => hi (congrArg Fin.val e)
          have h2 : i ≠ ⟨p.val, hp⟩ := fun e => hi (congrArg Fin.val e)
          simp [h1, h2]
      rw [hpref, xorSum_single_true ⟨p.val, hp⟩ v]
      simp only [hne, ↓reduceIte, bool_xor_false]
    · have hpv : p.val = k := by
        have hlt := p.isLt
        omega
      have heq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = p := Fin.ext hpv.symm
      have hpref : xorSum k (fun i =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = p then v else false) = false := by
        refine Eq.trans (xorSum_congr ?_) (xorSum_zero k)
        intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ p := by
          intro e
          have hval : i.val = p.val := congrArg Fin.val e
          omega
        simp [hne]
      rw [hpref]
      simp only [heq, ↓reduceIte, bool_false_xor]

theorem xorSum_decide_eq {k : Nat} (p : Fin k) (g : Fin k → Bool) :
    xorSum k (fun i => decide (i = p) && g i) = g p := by
  have hcongr : xorSum k (fun i => decide (i = p) && g i) =
      xorSum k (fun i => if i = p then g p else false) := by
    apply xorSum_congr
    intro i
    by_cases hi : i = p
    · subst hi
      simp
    · simp [hi]
  rw [hcongr]
  exact xorSum_single_true p (g p)

theorem xorSum_swap : ∀ (m n : Nat) (f : Fin m → Fin n → Bool),
    xorSum m (fun i => xorSum n (fun j => f i j)) =
    xorSum n (fun j => xorSum m (fun i => f i j))
  | 0, n, _ => by
    simp only [xorSum]
    exact (xorSum_zero n).symm
  | m + 1, n, f => by
    simp only [xorSum]
    rw [xorSum_swap m n (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← xorSum_xor]

/-- Dot-product linearity over `F_2`. -/
theorem dotProd_xor_right {n : Nat} (a x y : Fin n → Bool) :
    xorSum n (fun j => a j && xor (x j) (y j)) =
      xor (xorSum n (fun j => a j && x j)) (xorSum n (fun j => a j && y j)) := by
  have hcongr : xorSum n (fun j => a j && xor (x j) (y j)) =
      xorSum n (fun j => xor (a j && x j) (a j && y j)) := by
    apply xorSum_congr
    intro j
    exact bool_and_xor_left (a j) (x j) (y j)
  rw [hcongr]
  exact xorSum_xor n (fun j => a j && x j) (fun j => a j && y j)

/-! ## Section 2: `F_2` Matrices, Rank Factorizations, and Rank Subadditivity -/

/-- An `m × n` matrix over `F_2`. -/
abbrev F2Matrix (m n : Nat) : Type := Fin m → Fin n → Bool

/-- Zero `m × n` matrix over `F_2`. -/
def matZero (m n : Nat) : F2Matrix m n := fun _ _ => false

/-- Entrywise XOR of two `m × n` matrices over `F_2`. -/
def matXor {m n : Nat} (A B : F2Matrix m n) : F2Matrix m n :=
  fun i j => xor (A i j) (B i j)

/-- Finite XOR sum of `P` matrices over `F_2`. -/
def matXorSum {m n : Nat} : (P : Nat) → (Fin P → F2Matrix m n) → F2Matrix m n
  | 0, _ => matZero m n
  | P + 1, A =>
    matXor (matXorSum P (fun p => A ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩))
           (A ⟨P, Nat.lt_succ_self P⟩)

/-- Matrix-vector multiplication `M x` over `F_2`. -/
def mulVec {m n : Nat} (M : F2Matrix m n) (x : Fin n → Bool) : Fin m → Bool :=
  fun i => xorSum n (fun j => M i j && x j)

/-- Exact rank-`r` factorization over `F_2`: `M = U · V` with inner dimension `r`. -/
def HasF2Factor {m n : Nat} (M : F2Matrix m n) (r : Nat) : Prop :=
  ∃ (U : F2Matrix m r) (V : F2Matrix r n),
    ∀ (i : Fin m) (j : Fin n), M i j = xorSum r (fun t => U i t && V t j)

theorem f2_factor_zero (m n : Nat) : HasF2Factor (matZero m n) 0 :=
  ⟨fun _ t => Fin.elim0 t, fun t _ => Fin.elim0 t, fun _ _ => rfl⟩

/-- Submatrices inherit rank-`r` factorizations. -/
theorem f2_factor_submatrix {m n k l r : Nat} {M : F2Matrix m n}
    (hfac : HasF2Factor M r) (rowMap : Fin k → Fin m) (colMap : Fin l → Fin n) :
    HasF2Factor (fun a b => M (rowMap a) (colMap b)) r := by
  obtain ⟨U, V, hUV⟩ := hfac
  exact ⟨fun a t => U (rowMap a) t, fun t b => V t (colMap b),
    fun a b => hUV (rowMap a) (colMap b)⟩

/-- Exact rank subadditivity under binary matrix XOR over `F_2`. -/
theorem f2_factor_xor {m n r1 r2 : Nat} {A B : F2Matrix m n}
    (hA : HasF2Factor A r1) (hB : HasF2Factor B r2) :
    HasF2Factor (matXor A B) (r1 + r2) := by
  obtain ⟨U1, V1, h1⟩ := hA
  obtain ⟨U2, V2, h2⟩ := hB
  let U : F2Matrix m (r1 + r2) := fun i t =>
    if h : t.val < r1 then U1 i ⟨t.val, h⟩ else U2 i ⟨t.val - r1, by omega⟩
  let V : F2Matrix (r1 + r2) n := fun t j =>
    if h : t.val < r1 then V1 ⟨t.val, h⟩ j else V2 ⟨t.val - r1, by omega⟩ j
  refine ⟨U, V, fun i j => ?_⟩
  rw [xorSum_append r1 r2]
  have hleft : xorSum r1 (fun t =>
      U i ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right r1 r2)⟩ &&
      V ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right r1 r2)⟩ j) = A i j := by
    rw [h1 i j]
    apply xorSum_congr
    intro t
    dsimp only [U, V]
    simp [t.isLt]
  have hright : xorSum r2 (fun t =>
      U i ⟨r1 + t.val, Nat.add_lt_add_left t.isLt r1⟩ &&
      V ⟨r1 + t.val, Nat.add_lt_add_left t.isLt r1⟩ j) = B i j := by
    rw [h2 i j]
    apply xorSum_congr
    intro t
    dsimp only [U, V]
    have hnot : ¬ (r1 + t.val < r1) := by omega
    simp only [hnot, ↓reduceDIte]
    have hsub : (⟨r1 + t.val - r1, by have ht := t.isLt; omega⟩ : Fin r2) = t :=
      Fin.ext (Nat.add_sub_cancel_left r1 t.val)
    rw [hsub]
  rw [hleft, hright]
  rfl

/-- Exact rank subadditivity for any `P`-term finite XOR sum over `F_2`. -/
theorem f2_factor_finSum {m n : Nat} : ∀ (P : Nat) (A : Fin P → F2Matrix m n) (r : Fin P → Nat),
    (∀ p : Fin P, HasF2Factor (A p) (r p)) →
    HasF2Factor (matXorSum P A) (finSum P r)
  | 0, _, _, _ => f2_factor_zero m n
  | P + 1, A, r, h => by
    simp only [matXorSum, finSum]
    exact f2_factor_xor
      (f2_factor_finSum P
        (fun p => A ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩)
        (fun p => r ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩)
        (fun p => h ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩))
      (h ⟨P, Nat.lt_succ_self P⟩)

/-- Matrix-vector multiplication factors through any rank-`r` factorization `(U, V)`. -/
theorem f2_factor_mulVec_factors {m n r : Nat} {M : F2Matrix m n}
    (U : F2Matrix m r) (V : F2Matrix r n)
    (hUV : ∀ i j, M i j = xorSum r (fun t => U i t && V t j))
    (x : Fin n → Bool) :
    mulVec M x = mulVec U (mulVec V x) := by
  funext i
  unfold mulVec
  have h1 : xorSum n (fun j => M i j && x j) =
      xorSum n (fun j => xorSum r (fun t => (U i t && V t j) && x j)) := by
    apply xorSum_congr
    intro j
    rw [hUV i j, ← xorSum_and_right]
  rw [h1, xorSum_swap n r]
  apply xorSum_congr
  intro t
  rw [← xorSum_and_left]
  apply xorSum_congr
  intro j
  exact bool_and_assoc (U i t) (V t j) (x j)

/-! ## Section 3: Pigeonhole Rank Lower Bound and Full-Rank Permutation Theorem -/

theorem two_pow_lt_two_pow : ∀ {a b : Nat}, a < b → 2 ^ a < 2 ^ b
  | a, 0, h => absurd h (Nat.not_lt_zero a)
  | a, b + 1, h => by
    have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    by_cases hab : a < b
    · have ih := two_pow_lt_two_pow hab
      omega
    · have heq : a = b := by omega
      subst heq
      omega

/-- Every `m × n` `F_2` matrix whose `mulVec` map is injective on `BitString n`
    has rank at least `n` (proved constructively via `pigeonhole_compression_collision`). -/
theorem f2_factor_injective_le {m n r : Nat} {M : F2Matrix m n}
    (hfac : HasF2Factor M r)
    (hinj : ∀ x y : BitString n, mulVec M x = mulVec M y → x = y) :
    n ≤ r := by
  apply Nat.le_of_not_lt
  intro hlt
  obtain ⟨U, V, hUV⟩ := hfac
  have hpow : 2 ^ r < 2 ^ n := two_pow_lt_two_pow hlt
  let c : Fin (2 ^ n) → Fin (2 ^ r) := fun k => encodeBits (mulVec V (decodeBits k))
  obtain ⟨k1, k2, hne, hcoll⟩ := pigeonhole_compression_collision hpow c
  have hV : mulVec V (decodeBits k1) = mulVec V (decodeBits k2) :=
    encodeBits_injective hcoll
  have hM : mulVec M (decodeBits k1) = mulVec M (decodeBits k2) := by
    rw [f2_factor_mulVec_factors U V hUV (decodeBits k1),
      f2_factor_mulVec_factors U V hUV (decodeBits k2), hV]
  have hdec : decodeBits k1 = decodeBits k2 := hinj _ _ hM
  have hk : k1 = k2 := by
    rw [← encodeBits_decodeBits k1, ← encodeBits_decodeBits k2, hdec]
  exact hne hk

/-- Permutation matrix `(permMatrix π)_{i,j} = [π(j) = i]` over `F_2`. -/
def permMatrix {N : Nat} (π : FinPerm N) : F2Matrix N N :=
  fun i j => decide (π.toFun j = i)

/-- Identity permutation on `Fin N`. -/
def finPermId (N : Nat) : FinPerm N where
  toFun := fun i => i
  invFun := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem mulVec_permMatrix {N : Nat} (π : FinPerm N) (x : BitString N) (i : Fin N) :
    mulVec (permMatrix π) x i = x (π.invFun i) := by
  unfold mulVec permMatrix
  have hcongr : xorSum N (fun j => decide (π.toFun j = i) && x j) =
      xorSum N (fun j => decide (j = π.invFun i) && x j) := by
    apply xorSum_congr
    intro j
    by_cases hj : j = π.invFun i
    · subst hj
      simp [π.right_inv]
    · have hne : π.toFun j ≠ i := by
        intro heq
        have hinv := congrArg π.invFun heq
        rw [π.left_inv] at hinv
        exact hj hinv
      simp [hj, hne]
  rw [hcongr]
  exact xorSum_decide_eq (π.invFun i) x

theorem f2_perm_matrix_mulVec_injective {N : Nat} (π : FinPerm N) :
    ∀ x y : BitString N, mulVec (permMatrix π) x = mulVec (permMatrix π) y → x = y := by
  intro x y h
  funext j
  have hi := congrFun h (π.toFun j)
  rw [mulVec_permMatrix, mulVec_permMatrix, π.left_inv] at hi
  exact hi

/-- Every `N × N` permutation matrix over `F_2` has full `F_2` rank `≥ N`. -/
theorem f2_perm_matrix_full_rank {N r : Nat} (π : FinPerm N)
    (hfac : HasF2Factor (permMatrix π) r) : N ≤ r :=
  f2_factor_injective_le hfac (f2_perm_matrix_mulVec_injective π)

/-! ## Section 5: Bitmask Matrix Helper and Left-Inverse Kernel Lemma -/

/-- Helper: decode a small bitmask table into an `F2Matrix` using kernel-fast `bitAt`. -/
def maskMat {m n : Nat} (rowMasks : Fin m → Nat) : F2Matrix m n :=
  fun i j => bitAt (rowMasks i) j.val

/-- Left-inverse theorem over `F_2`: if `L * E = I_n` and `E * c = 0`, then `c = 0`. -/
theorem f2_left_inv_kernel_zero {n : Nat} (L E : F2Matrix n n)
    (hinv : ∀ i j : Fin n, xorSum n (fun k => L i k && E k j) = decide (i = j))
    (c : Fin n → Bool)
    (hzero : ∀ k : Fin n, mulVec E c k = false) :
    ∀ i : Fin n, c i = false := by
  intro i
  have h1 : mulVec (permMatrix (finPermId n)) c i = mulVec L (mulVec E c) i := by
    have hfac : ∀ a b : Fin n, permMatrix (finPermId n) a b =
        xorSum n (fun k => L a k && E k b) := by
      intro a b
      rw [hinv a b]
      unfold permMatrix finPermId
      by_cases h : b = a
      · subst h; simp
      · have hne : a ≠ b := Ne.symm h
        simp [h, hne]
    exact congrFun (f2_factor_mulVec_factors L E hfac c) i
  have hleft : mulVec (permMatrix (finPermId n)) c i = c i := by
    rw [mulVec_permMatrix]
    rfl
  have hright : mulVec L (mulVec E c) i = false := by
    change xorSum n (fun k => L i k && mulVec E c k) = false
    refine Eq.trans (xorSum_congr ?_) (xorSum_zero n)
    intro k
    rw [hzero k]
    cases L i k <;> rfl
  rw [← hleft, h1, hright]

end QuadraticRigidity.Prelims
