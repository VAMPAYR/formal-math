import FlatteningBarriers.ExteriorCatalan
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Universal Structure of `K_r`, Wedge-Adjoint Duality, Multigraph Kernels, and Global Closure

This module formalizes Theorem 3.13 (Subsection 3.3 of *Barriers for Linear and
Kronecker--Koszul Flattenings of 3-Tensors*, version 3, `flattening_barriers.tex`)
unconditionally from Mathlib v4.28.0, `TropicalCatalan`, and `ExteriorCatalan`
(zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms):

- Section 1 (Part 2a): exterior derivation `extDeriv` (`D(t^m) = m t^{m - 1}`),
  exact commutation `T̃_r ∘ D = D ∘ T̃_r`, and invariance `D(K_r) ⊆ K_r` for all `r ≥ 1`;
- Section 2 (Part 2b): exact top-exponent recurrence
  `T̃_{r+1}(t^M ∧ η) = t^{M+1} ∧ T̃_r(η) - t^M ∧ T̃_r^{[1]}(η)`, leading-term descent
  `η_0 ∈ ker(T̃_r)`, and the shuffle-commutator identity for `T_r^{[1]}`;
- Section 3 (Part 3a–3c): exact `q = 2p` `q`-Euler identity and Zariski-generic
  surjectivity with kernel dimension `C_p`, exact `2 × 2` block lower-triangular
  decomposition of `T̃_{p, t^{2p+1}}`, explicit wedge-adjoint `S_{p, t^{2p+1}}`,
  Hilbert-series duality `dim (coker T̃)_d = dim (ker S)_{p^2+p+1-d}`, and `p = 2`
  diagonal non-conjugacy (`2/3 ≠ 3/2`);
- Section 4 (Part 4): universal all-`r` directed-multigraph Cauchy-residue kernel
  family `W_{a, G, k} ∈ ker(T_r^{signless})` via exact polynomial Hermite residues;
- Section 5 (Part 1): general exact-integer certificate lifting theorem
  `global_closure_from_Z_certs` (zero modular assumptions), native Lean kernel
  closure of `p ∈ {1, 2, 3, 4}` (`C_1 = 1, C_2 = 2, C_3 = 5, C_4 = 14`), and
  `theorem_3_13_part1_from_certs` for `p ∈ {5, 6}` backed by `verify_v3_catalan.py`.
-/

open scoped BigOperators Matrix Polynomial
open Finset

namespace FlatteningBarriers

noncomputable section

/-! ## Section 1: Exterior Derivation `D` and Commutation with `T̃_r` (Theorem 3.13(2a)) -/

/-- Exterior derivation `D(t^m) = m t^{m - 1}` on `SubNat r` basis elements. -/
def extDerivBasis {R : Type*} [CommRing R] {r : ℕ} (S : SubNat r) : ExtPolyR R r :=
  ∑ x ∈ S.1.attach,
    if h : 1 ≤ x.1 ∧ (x.1 - 1) ∉ S.1 then
      (x.1 : R) • Finsupp.single
        ⟨insert (x.1 - 1) (S.1.erase x.1), by
          rw [Finset.card_insert_of_notMem (fun hm => h.2 (Finset.mem_of_mem_erase hm)),
            Finset.card_erase_of_mem x.2, S.2]
          have hpos : 0 < S.1.card := Finset.card_pos.mpr ⟨x.1, x.2⟩
          omega⟩ 1
    else 0

/-- Exterior derivation `D : ⋀^r R[t] → ⋀^r R[t]`. -/
def extDerivR {R : Type*} [CommRing R] (r : ℕ) : ExtPolyR R r →ₗ[R] ExtPolyR R r :=
  Finsupp.lsum R fun S => LinearMap.smulRight LinearMap.id (extDerivBasis S)

/-- Complex exterior derivation `D : ⋀^r ℂ[t] → ⋀^r ℂ[t]`. -/
abbrev extDeriv (r : ℕ) : ExtPoly r →ₗ[ℂ] ExtPoly r :=
  extDerivR (R := ℂ) r

lemma extDerivR_single {R : Type*} [CommRing R] (r : ℕ) (S : SubNat r) (c : R) :
    extDerivR r (Finsupp.single S c) = c • extDerivBasis S := by
  simp [extDerivR]

/-- Leibniz rule for `extDerivR` on `wedgeMonoR m`. -/
lemma extDerivR_wedgeMono {R : Type*} [CommRing R] {r : ℕ} (m : ℕ) (ω : ExtPolyR R r) :
    extDerivR (r + 1) (wedgeMonoR m ω) =
      (if 1 ≤ m then (m : R) • wedgeMonoR (m - 1) ω else 0) +
      wedgeMonoR m (extDerivR r ω) := by
  induction ω using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add, map_add]
    split_ifs
    · simp only [smul_add]; abel
    · simp only [zero_add]
  | single S c =>
    rw [wedgeMonoR_single, map_smul, extDerivR_single, map_smul]
    have hsm : (if 1 ≤ m then (m : R) • wedgeMonoR (m - 1) (Finsupp.single S c) else 0) =
        c • (if 1 ≤ m then (m : R) • wedgeMonoBasis (R := R) (m - 1) S else 0) := by
      split_ifs
      · rw [wedgeMonoR_single, smul_comm]
      · simp
    rw [hsm, ← smul_add]
    congr 1
    -- Prove on a single basis element `S : SubNat r`!
    by_cases hmS : m ∈ S.1
    · -- Case 1: `m ∈ S.1`, so `wedgeMonoBasis m S = 0`, LHS = 0!
      -- On RHS: `m ≥ 1 ∧ m - 1 ∉ S.1` cancels with the `x = m` term of `extDerivBasis S`!
      rw [wedgeMonoBasis, dif_neg (not_not.mpr hmS), map_zero]
      symm
      rw [extDerivBasis, map_sum]
      rw [Finset.sum_eq_single ⟨m, hmS⟩]
      · by_cases hm1 : 1 ≤ m
        · rw [if_pos hm1]
          by_cases hpred : m - 1 ∉ S.1
          · rw [dif_pos ⟨hm1, hpred⟩, map_smul, wedgeMonoR_single, wedgeMonoBasis, wedgeMonoBasis,
              dif_pos hpred, dif_pos (by simp [Finset.mem_insert, Finset.mem_erase]; omega)]
            have hset : (⟨insert m (insert (m - 1) (S.1.erase m)), by
                rw [Finset.card_insert_of_notMem (by simp [Finset.mem_insert, Finset.mem_erase]; omega),
                  Finset.card_insert_of_notMem (fun hm => hpred (Finset.mem_of_mem_erase hm)),
                  Finset.card_erase_of_mem hmS, S.2]
                have hpos : 0 < S.1.card := Finset.card_pos.mpr ⟨m, hmS⟩; omega⟩ : SubNat (r + 1)) =
                ⟨insert (m - 1) S.1, by rw [Finset.card_insert_of_notMem hpred, S.2]⟩ := by
              apply Subtype.ext; ext u; simp only [Finset.mem_insert, Finset.mem_erase]
              by_cases hum : u = m
              · subst hum; simp [hmS]
              · simp [hum]
            dsimp only
            rw [hset, one_smul, smul_smul, smul_smul, ← add_smul]
            have hflt : (insert (m - 1) (S.1.erase m)).filter (· < m) =
                insert (m - 1) (S.1.filter (· < m - 1)) := by
              ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨rfl | ⟨hne, huS⟩, hlt⟩
                · exact Or.inl rfl
                · by_cases hup : u = m - 1
                  · exact Or.inl hup
                  · exact Or.inr ⟨huS, by omega⟩
              · rintro (rfl | ⟨huS, hlt⟩)
                · exact ⟨Or.inl rfl, by omega⟩
                · exact ⟨Or.inr ⟨by omega, huS⟩, by omega⟩
            rw [hflt, Finset.card_insert_of_notMem (by simp [hpred]), pow_succ]
            have h0 : (m : R) * (-1 : R) ^ (S.1.filter (· < m - 1)).card +
                (m : R) * ((-1 : R) ^ (S.1.filter (· < m - 1)).card * (-1 : R)) = 0 := by ring
            rw [h0, zero_smul]
          · rw [dif_neg (fun h => hpred h.2), wedgeMonoBasis, dif_neg hpred, smul_zero, map_zero, add_zero]
        · rw [if_neg hm1, dif_neg (fun h => hm1 h.1), map_zero, add_zero]
      · intro x _ hne
        have hxm : x.1 ≠ m := fun h => hne (Subtype.ext h)
        split_ifs with h
        · rw [map_smul, wedgeMonoR_single, wedgeMonoBasis,
            dif_neg (not_not.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxm.symm, hmS⟩))),
            smul_zero, smul_zero]
        · simp
      · intro h; exact absurd (Finset.mem_attach _ _) h
    · -- Case 2: `m ∉ S.1`. Let `T = insert m S.1`. Split `extDerivBasis T` into `x = m` and `x ∈ S.1`!
      rw [wedgeMonoBasis, dif_pos hmS, map_smul, extDerivR_single, one_smul]
      let T : SubNat (r + 1) := ⟨insert m S.1, by rw [Finset.card_insert_of_notMem hmS, S.2]⟩
      change (-1 : R) ^ (S.1.filter (· < m)).card • extDerivBasis T = _
      unfold extDerivBasis
      rw [Finset.smul_sum, map_sum]
      -- Pull out `x = m` from `T.1.attach`!
      have hmT : m ∈ T.1 := Finset.mem_insert_self m S.1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_attach T.1 ⟨m, hmT⟩)]
      -- Match the `x = m` term with `if 1 ≤ m then m • wedgeMonoBasis (m - 1) S else 0`!
      have hterm_m : (-1 : R) ^ (S.1.filter (· < m)).card •
          (if h : 1 ≤ m ∧ (m - 1) ∉ T.1 then
            (m : R) • Finsupp.single ⟨insert (m - 1) (T.1.erase m), by
              rw [Finset.card_insert_of_notMem (fun hm => h.2 (Finset.mem_of_mem_erase hm)),
                Finset.card_erase_of_mem hmT, T.2]; omega⟩ 1
          else 0) =
          if 1 ≤ m then (m : R) • wedgeMonoBasis (R := R) (m - 1) S else 0 := by
        by_cases hm1 : 1 ≤ m
        · rw [if_pos hm1]
          have hiff : (m - 1) ∉ T.1 ↔ (m - 1) ∉ S.1 := by
            simp only [T, Finset.mem_insert, not_or]
            exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
          by_cases hpS : (m - 1) ∉ S.1
          · rw [dif_pos ⟨hm1, hiff.mpr hpS⟩, wedgeMonoBasis, dif_pos hpS]
            have hset : (⟨insert (m - 1) (T.1.erase m), by
                rw [Finset.card_insert_of_notMem (fun hm => (hiff.mpr hpS) (Finset.mem_of_mem_erase hm)),
                  Finset.card_erase_of_mem hmT, T.2]; omega⟩ : SubNat (r + 1)) =
                ⟨insert (m - 1) S.1, by rw [Finset.card_insert_of_notMem hpS, S.2]⟩ := by
              apply Subtype.ext; simp [T, Finset.erase_insert hmS]
            have hflt : S.1.filter (· < m) = S.1.filter (· < m - 1) := by
              ext u; simp only [Finset.mem_filter]
              exact ⟨fun ⟨huS, hlt⟩ => ⟨huS, by have : u ≠ m - 1 := fun h => hpS (h ▸ huS); omega⟩,
                     fun ⟨huS, hlt⟩ => ⟨huS, by omega⟩⟩
            rw [hset, hflt, smul_smul, smul_smul, mul_comm]
          · rw [dif_neg (fun h => hpS (hiff.mp h.2)), wedgeMonoBasis, dif_neg hpS, smul_zero, smul_zero]
        · rw [if_neg hm1, dif_neg (fun h => hm1 h.1), smul_zero]
      rw [hterm_m]; congr 1
      -- Match the remaining sum over `T.1.attach.erase ⟨m, hmT⟩` with `S.1.attach`!
      refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left
          (fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h))⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun y _ => ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩,
          Finset.mem_erase.mpr ⟨fun h => hmS ((show y.1 = m from congrArg Subtype.val h) ▸ y.2), Finset.mem_attach _ _⟩, rfl⟩)
        (fun x hx => ?_)
      have hxm : x.1 ≠ m := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
      have hxS : x.1 ∈ S.1 := (Finset.mem_insert.mp x.2).resolve_left hxm
      dsimp only
      by_cases hx1 : 1 ≤ x.1
      · by_cases hpm : x.1 - 1 = m
        · -- `x - 1 = m`: `x - 1 ∈ T`, so LHS = 0; on RHS `m = x - 1 ∈ insert (x - 1) (S.erase x)`, so RHS = 0!
          have h1 : ¬ (1 ≤ x.1 ∧ (x.1 - 1) ∉ T.1) := fun h => h.2 (hpm ▸ hmT)
          rw [dif_neg h1, smul_zero]
          by_cases hpS : (x.1 - 1) ∉ S.1
          · have hmem : m ∈ insert (x.1 - 1) (S.1.erase x.1) := by rw [← hpm]; exact Finset.mem_insert_self _ _
            rw [dif_pos ⟨hx1, hpS⟩, map_smul, wedgeMonoR_single, wedgeMonoBasis,
              dif_neg (not_not.mpr hmem), smul_zero, smul_zero]
          · rw [dif_neg (fun h => hpS h.2), map_zero]
        · have hiff : (x.1 - 1) ∉ T.1 ↔ (x.1 - 1) ∉ S.1 := by
            simp only [T, Finset.mem_insert, not_or]
            exact ⟨fun h => h.2, fun h => ⟨hpm, h⟩⟩
          by_cases hpS : (x.1 - 1) ∉ S.1
          · rw [dif_pos ⟨hx1, hiff.mpr hpS⟩, dif_pos ⟨hx1, hpS⟩, map_smul, wedgeMonoR_single, wedgeMonoBasis]
            have hm_not : m ∉ insert (x.1 - 1) (S.1.erase x.1) := by
              simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
              exact ⟨Ne.symm hpm, fun _ hm => hmS hm⟩
            rw [dif_pos hm_not]
            have hset : (⟨insert (x.1 - 1) (T.1.erase x.1), by
                rw [Finset.card_insert_of_notMem (fun hm => (hiff.mpr hpS) (Finset.mem_of_mem_erase hm)),
                  Finset.card_erase_of_mem x.2, T.2]; omega⟩ : SubNat (r + 1)) =
                ⟨insert m (insert (x.1 - 1) (S.1.erase x.1)), by
                  rw [Finset.card_insert_of_notMem hm_not,
                    Finset.card_insert_of_notMem (fun hm => hpS (Finset.mem_of_mem_erase hm)),
                    Finset.card_erase_of_mem hxS, S.2]
                  have hpos : 0 < S.1.card := Finset.card_pos.mpr ⟨x.1, hxS⟩; omega⟩ := by
              apply Subtype.ext; ext u; simp only [T, Finset.mem_insert, Finset.mem_erase]
              by_cases hum : u = m
              · subst hum; simp [Ne.symm hxm]
              · simp [hum]
            have hflt : (insert (x.1 - 1) (S.1.erase x.1)).filter (· < m) = S.1.filter (· < m) ∨
                ((insert (x.1 - 1) (S.1.erase x.1)).filter (· < m)).card = (S.1.filter (· < m)).card := by
              right
              -- Since `x ≠ m` and `x - 1 ≠ m`, `x < m ↔ x - 1 < m`!
              by_cases hlt : x.1 < m
              · have h1 : (insert (x.1 - 1) (S.1.erase x.1)).filter (· < m) =
                    insert (x.1 - 1) ((S.1.filter (· < m)).erase x.1) := by
                  ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro ⟨rfl | ⟨hne, huS⟩, hul⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hne, huS, hul⟩
                  · rintro (rfl | ⟨hne, huS, hul⟩)
                    · exact ⟨Or.inl rfl, by omega⟩
                    · exact ⟨Or.inr ⟨hne, huS⟩, hul⟩
                rw [h1, Finset.card_insert_of_notMem (fun h => hpS (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1),
                  Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hxS, hlt⟩)]
                have hpos : 0 < (S.1.filter (· < m)).card := Finset.card_pos.mpr ⟨x.1, Finset.mem_filter.mpr ⟨hxS, hlt⟩⟩
                omega
              · have h1 : (insert (x.1 - 1) (S.1.erase x.1)).filter (· < m) = S.1.filter (· < m) := by
                  ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro ⟨rfl | ⟨_, huS⟩, hul⟩
                    · omega
                    · exact ⟨huS, hul⟩
                  · rintro ⟨huS, hul⟩
                    exact ⟨Or.inr ⟨by omega, huS⟩, hul⟩
                rw [h1]
            have hcard_flt : ((insert (x.1 - 1) (S.1.erase x.1)).filter (· < m)).card = (S.1.filter (· < m)).card :=
              hflt.elim (fun h => congrArg Finset.card h) id
            rw [hset, hcard_flt]
            simp only [smul_smul, one_mul, mul_comm]
          · rw [dif_neg (fun h => hpS (hiff.mp h.2)), dif_neg (fun h => hpS h.2), smul_zero, map_zero]
      · rw [dif_neg (fun h => hx1 h.1), dif_neg (fun h => hx1 h.1), smul_zero, map_zero]

/-- Leibniz rule for `extDerivR` on `wedgePolyR f`. -/
lemma extDerivR_wedgePoly {R : Type*} [CommRing R] {r : ℕ} (f : R[X]) (ω : ExtPolyR R r) :
    extDerivR (r + 1) (wedgePolyR f ω) =
      wedgePolyR (Polynomial.derivative f) ω + wedgePolyR f (extDerivR r ω) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [wedgePolyR_add, LinearMap.add_apply, map_add, hp, hq, map_add, wedgePolyR_add,
      LinearMap.add_apply, LinearMap.add_apply]
    abel
  | monomial n c =>
    rw [wedgePolyR_monomial, LinearMap.smul_apply, map_smul, extDerivR_wedgeMono,
      Polynomial.derivative_monomial, wedgePolyR_monomial, LinearMap.smul_apply, smul_add]
    congr 1
    cases n with
    | zero => simp
    | succ n' =>
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel, smul_smul]

/-- Leibniz rule for `extDerivR` on `evalWedgeR v`. -/
lemma extDerivR_evalWedge {R : Type*} [CommRing R] :
    ∀ {r : ℕ} (v : Fin r → R[X]),
      extDerivR r (evalWedgeR v) =
        ∑ j : Fin r, evalWedgeR (Function.update v j (Polynomial.derivative (v j)))
  | 0, _ => by
    simp only [evalWedgeR, extDerivR_single, one_smul, extDerivBasis, Finset.attach_empty,
      Finset.sum_empty, Finset.univ_eq_empty]
  | r + 1, v => by
    rw [Fin.sum_univ_succ]
    change extDerivR (r + 1) (wedgePolyR (v 0) (evalWedgeR fun t => v t.succ)) =
      wedgePolyR (Function.update v 0 (Polynomial.derivative (v 0)) 0)
        (evalWedgeR fun t => Function.update v 0 (Polynomial.derivative (v 0)) t.succ) +
      ∑ j : Fin r, wedgePolyR (Function.update v j.succ (Polynomial.derivative (v j.succ)) 0)
        (evalWedgeR fun t => Function.update v j.succ (Polynomial.derivative (v j.succ)) t.succ)
    rw [extDerivR_wedgePoly, extDerivR_evalWedge (fun t => v t.succ), map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
    congr 1; congr 1; funext t
    by_cases htj : t = j
    · subst htj; simp
    · simp [htj, Fin.succ_inj]

private lemma shiftSubset_some_val {r : ℕ} {S S' : SubNat r} {A : Finset ℕ}
    (h : shiftSubset S A = some S') :
    S'.1 = S.1.image (fun x => if x ∈ A then x + 1 else x) := by
  unfold shiftSubset at h; dsimp only at h
  by_cases hc : (S.1.image (fun x => if x ∈ A then x + 1 else x)).card = r
  · rw [dif_pos hc] at h; exact (congrArg Subtype.val (Option.some.inj h)).symm
  · rw [dif_neg hc] at h; cases h

private lemma mem_support_wedgeMonoBasis {R : Type*} [CommRing R] {r : ℕ} {m : ℕ} {S : SubNat r} {T : SubNat (r + 1)}
    (h : T ∈ (wedgeMonoBasis (R := R) m S).support) :
    m ∉ S.1 ∧ T.1 = insert m S.1 := by
  unfold wedgeMonoBasis at h
  by_cases hnot : m ∉ S.1
  · rw [dif_pos hnot] at h
    have hEq := Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul h))
    exact ⟨hnot, congrArg Subtype.val hEq⟩
  · rw [dif_neg hnot] at h; simp at h

private lemma wedgePolyR_self_cs {R : Type*} [CommRing R] {r : ℕ} (p : R[X]) (ω : ExtPolyR R r) :
    wedgePolyR p (wedgePolyR p ω) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    simp only [wedgePolyR_add, LinearMap.add_apply, map_add, h₁, h₂, zero_add, add_zero]
    rw [wedgePolyR_anticomm p₁ p₂, add_neg_cancel]
  | monomial m c =>
    simp only [wedgePolyR_monomial, LinearMap.smul_apply, map_smul, wedgeMonoR_self, smul_zero]

private lemma evalWedgeR_dup_cs {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (v : Fin m → R[X]) {i j : Fin m}, i < j → v i = v j → evalWedgeR v = 0
  | 0, _, i, _, _, _ => Fin.elim0 i
  | m + 1, v, i, j, hij, hvij => by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j' =>
        have hmk : ∀ {k : ℕ} (f : R[X]) (w : Fin k → R[X]) (idx : Fin k),
            w idx = f → wedgePolyR f (evalWedgeR w) = 0 := by
          intro k; induction k with
          | zero => intro _ _ idx; exact Fin.elim0 idx
          | succ k ihk =>
            intro f w idx hidx
            cases idx using Fin.cases with
            | zero =>
              change wedgePolyR f (wedgePolyR (w 0) (evalWedgeR (fun t => w t.succ))) = 0
              rw [hidx]; exact wedgePolyR_self_cs f _
            | succ idx' =>
              change wedgePolyR f (wedgePolyR (w 0) (evalWedgeR (fun t => w t.succ))) = 0
              rw [wedgePolyR_anticomm, ihk f (fun t => w t.succ) idx' hidx, map_zero, neg_zero]
        exact hmk (v 0) (fun t => v t.succ) j' hvij.symm
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j' =>
        change wedgePolyR (v 0) (evalWedgeR (fun t => v t.succ)) = 0
        rw [evalWedgeR_dup_cs (fun t => v t.succ) (Fin.succ_lt_succ_iff.mp hij) hvij, map_zero]

private lemma evalWedgeR_swap0_cs {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (g : Fin (k + 1) → R[X]) (j : Fin k),
      evalWedgeR (g ∘ Equiv.swap 0 j.succ) = -(evalWedgeR g)
  | 0, _, j => Fin.elim0 j
  | k' + 1, g, j => by
    cases j using Fin.cases with
    | zero =>
      change wedgePolyR (g 1) (wedgePolyR (g 0) (evalWedgeR (fun t => g t.succ.succ))) =
        -(wedgePolyR (g 0) (wedgePolyR (g 1) (evalWedgeR (fun t => g t.succ.succ))))
      exact wedgePolyR_anticomm (g 1) (g 0) _
    | succ j' =>
      have h10 : (1 : Fin (k' + 2)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
      have hj0 : j'.succ.succ ≠ (0 : Fin (k' + 2)) := Fin.succ_ne_zero _
      have hj1 : j'.succ.succ ≠ (1 : Fin (k' + 2)) := fun h => Fin.succ_ne_zero j' (Fin.succ_injective _ h)
      have hcomp : Equiv.swap (0 : Fin (k' + 2)) j'.succ.succ =
          Equiv.swap 1 j'.succ.succ * Equiv.swap 0 1 * Equiv.swap 1 j'.succ.succ := by
        ext t
        by_cases h0 : t = 0
        · subst h0; simp [Equiv.swap_apply_of_ne_of_ne h10.symm hj0.symm]
        · by_cases h1 : t = 1
          · subst h1; simp [Equiv.swap_apply_of_ne_of_ne h10 hj1.symm, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
          · by_cases hj : t = j'.succ.succ
            · subst hj; simp [Equiv.swap_apply_of_ne_of_ne h10.symm hj0.symm]
            · simp [Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne h1 hj,
                Equiv.swap_apply_of_ne_of_ne h0 hj]
      rw [hcomp]
      have hfix0 : ∀ (h : Fin (k' + 2) → R[X]),
          evalWedgeR (h ∘ Equiv.swap 1 j'.succ.succ) = -(evalWedgeR h) := fun h => by
        change wedgePolyR (h (Equiv.swap 1 j'.succ.succ 0))
          (evalWedgeR (fun t : Fin (k' + 1) => h (Equiv.swap 1 j'.succ.succ t.succ))) =
          -(wedgePolyR (h 0) (evalWedgeR (fun t => h t.succ)))
        rw [Equiv.swap_apply_of_ne_of_ne h10.symm hj0.symm]
        have hsub : (fun t : Fin (k' + 1) => h (Equiv.swap 1 j'.succ.succ t.succ)) =
            (fun t => h t.succ) ∘ Equiv.swap 0 j'.succ := by
          funext t
          by_cases ht0 : t = 0
          · subst ht0; simp
          · by_cases htj : t = j'.succ
            · subst htj; simp
            · have ht1 : t.succ ≠ 1 := fun heq => ht0 (Fin.succ_injective _ heq)
              have htjj : t.succ ≠ j'.succ.succ := fun heq => htj (Fin.succ_injective _ heq)
              simp only [Function.comp_apply]
              rw [Equiv.swap_apply_of_ne_of_ne ht1 htjj, Equiv.swap_apply_of_ne_of_ne ht0 htj]
        rw [hsub, evalWedgeR_swap0_cs (fun t => h t.succ) j', map_neg]
      have hswap01 : ∀ (h : Fin (k' + 2) → R[X]),
          evalWedgeR (h ∘ Equiv.swap 0 1) = -(evalWedgeR h) := fun h => by
        change wedgePolyR (h 1) (wedgePolyR (h 0) (evalWedgeR (fun t : Fin k' => h (Equiv.swap 0 1 t.succ.succ)))) =
          -(wedgePolyR (h 0) (wedgePolyR (h 1) (evalWedgeR (fun t : Fin k' => h t.succ.succ))))
        have ht2 : (fun t : Fin k' => h (Equiv.swap 0 1 t.succ.succ)) = fun t => h t.succ.succ := by
          funext t
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
            intro heq; exact Fin.succ_ne_zero t (Fin.succ_injective _ heq))]
        rw [ht2, wedgePolyR_anticomm]
      change evalWedgeR (((g ∘ Equiv.swap 1 j'.succ.succ) ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 j'.succ.succ) = _
      rw [hfix0, hswap01, hfix0, neg_neg]

private lemma evalWedgeR_swap_cs {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (f : Fin k → R[X]) {a b : Fin k}, a ≠ b →
      evalWedgeR (f ∘ Equiv.swap a b) = -(evalWedgeR f)
  | 0, _, a, _, _ => Fin.elim0 a
  | k + 1, f, a, b, hab => by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ b' => exact evalWedgeR_swap0_cs f b'
    | succ a' =>
      cases b using Fin.cases with
      | zero => rw [Equiv.swap_comm]; exact evalWedgeR_swap0_cs f a'
      | succ b' =>
        change wedgePolyR (f (Equiv.swap a'.succ b'.succ 0))
          (evalWedgeR (fun t => f (Equiv.swap a'.succ b'.succ t.succ))) =
          -(wedgePolyR (f 0) (evalWedgeR (fun t => f t.succ)))
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
        have hsub : (fun t : Fin k => f (Equiv.swap a'.succ b'.succ t.succ)) =
            (fun t => f t.succ) ∘ Equiv.swap a' b' := by
          funext t
          by_cases hta : t = a'
          · subst hta; simp
          · by_cases htb : t = b'
            · subst htb; simp
            · have hta' : t.succ ≠ a'.succ := fun h => hta (Fin.succ_injective _ h)
              have htb' : t.succ ≠ b'.succ := fun h => htb (Fin.succ_injective _ h)
              simp only [Function.comp_apply]
              rw [Equiv.swap_apply_of_ne_of_ne hta' htb', Equiv.swap_apply_of_ne_of_ne hta htb]
        rw [hsub, evalWedgeR_swap_cs (fun t => f t.succ) (fun h => hab (congrArg Fin.succ h)), map_neg]

private lemma evalWedgeR_perm_cs {R : Type*} [CommRing R] {r : ℕ}
    (w : Fin r → R[X]) (ρ : Equiv.Perm (Fin r)) :
    evalWedgeR (w ∘ ρ) = ((Equiv.Perm.sign ρ : ℤ) : R) • evalWedgeR w := by
  induction ρ using Equiv.Perm.swap_induction_on generalizing w with
  | one => simp
  | swap_mul ρ x y hxy ihρ =>
    change evalWedgeR ((w ∘ Equiv.swap x y) ∘ ρ) = _
    rw [ihρ (w ∘ Equiv.swap x y), evalWedgeR_swap_cs w hxy, map_mul, Equiv.Perm.sign_swap hxy]
    simp

/-- Helper: `TtildeR r (evalWedgeR v)` expressed as a sum over `B ⊆ Fin r` (`|B| < r`). -/
lemma TtildeR_evalWedge {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (v : Fin r → R[X]) :
    TtildeR r (evalWedgeR v) =
      ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r),
        ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) •
          wedgeMonoR (r - 1 - B.card)
            (evalWedgeR (fun j : Fin r => if j ∈ B then Polynomial.X * v j else v j)) := by
  -- Prove by induction on the number of non-monomial slots `m`, reducing to monomials via multilinearity!
  have hew_add : ∀ {k : ℕ} (u : Fin k → R[X]) (i : Fin k) (p q : R[X]),
      evalWedgeR (Function.update u i (p + q)) =
        evalWedgeR (Function.update u i p) + evalWedgeR (Function.update u i q) := by
    intro k
    induction k with
    | zero => intro _ i; exact Fin.elim0 i
    | succ k ihk =>
      intro u i p q
      cases i using Fin.cases with
      | zero =>
        change wedgePolyR (Function.update u 0 (p + q) 0) (evalWedgeR fun t => Function.update u 0 (p + q) t.succ) =
          wedgePolyR (Function.update u 0 p 0) (evalWedgeR fun t => Function.update u 0 p t.succ) +
          wedgePolyR (Function.update u 0 q 0) (evalWedgeR fun t => Function.update u 0 q t.succ)
        simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _), wedgePolyR_add, LinearMap.add_apply]
      | succ i' =>
        change wedgePolyR (Function.update u i'.succ (p + q) 0) (evalWedgeR fun t => Function.update u i'.succ (p + q) t.succ) =
          wedgePolyR (Function.update u i'.succ p 0) (evalWedgeR fun t => Function.update u i'.succ p t.succ) +
          wedgePolyR (Function.update u i'.succ q 0) (evalWedgeR fun t => Function.update u i'.succ q t.succ)
        simp only [Function.update_of_ne (Fin.succ_ne_zero i').symm]
        have hupd : ∀ f : R[X], (fun t : Fin k => Function.update u i'.succ f t.succ) =
            Function.update (fun t => u t.succ) i' f := fun f => funext fun t => by
          by_cases h : t = i'
          · subst h; simp
          · simp [h, Fin.succ_inj]
        rw [hupd, hupd, hupd, ihk (fun t => u t.succ) i' p q, map_add]
  have hew_smul : ∀ {k : ℕ} (u : Fin k → R[X]) (i : Fin k) (c : R) (p : R[X]),
      evalWedgeR (Function.update u i (c • p)) = c • evalWedgeR (Function.update u i p) := by
    intro k
    induction k with
    | zero => intro _ i; exact Fin.elim0 i
    | succ k ihk =>
      intro u i c p
      cases i using Fin.cases with
      | zero =>
        change wedgePolyR (Function.update u 0 (c • p) 0) (evalWedgeR fun t => Function.update u 0 (c • p) t.succ) =
          c • wedgePolyR (Function.update u 0 p 0) (evalWedgeR fun t => Function.update u 0 p t.succ)
        simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _), wedgePolyR_smul, LinearMap.smul_apply]
      | succ i' =>
        change wedgePolyR (Function.update u i'.succ (c • p) 0) (evalWedgeR fun t => Function.update u i'.succ (c • p) t.succ) =
          c • wedgePolyR (Function.update u i'.succ p 0) (evalWedgeR fun t => Function.update u i'.succ p t.succ)
        simp only [Function.update_of_ne (Fin.succ_ne_zero i').symm]
        have hupd : ∀ f : R[X], (fun t : Fin k => Function.update u i'.succ f t.succ) =
            Function.update (fun t => u t.succ) i' f := fun f => funext fun t => by
          by_cases h : t = i'
          · subst h; simp
          · simp [h, Fin.succ_inj]
        rw [hupd, hupd, ihk (fun t => u t.succ) i' c p, map_smul]
  have hew_zero_slot : ∀ {k : ℕ} (u : Fin k → R[X]) (i : Fin k),
      evalWedgeR (Function.update u i 0) = 0 := fun u i => by
    have := hew_smul u i 0 0; simpa using this
  have haux : ∀ (m : ℕ) (hm : m ≤ r) (u : Fin r → R[X]),
      (∀ j : Fin r, m ≤ j.1 → ∃ d : ℕ, u j = Polynomial.X ^ d) →
      TtildeR r (evalWedgeR u) =
        ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r),
          ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) •
            wedgeMonoR (r - 1 - B.card)
              (evalWedgeR (fun j : Fin r => if j ∈ B then Polynomial.X * u j else u j)) := by
    intro m
    induction m with
    | zero =>
      intro _ u hu
      choose d hd using fun j : Fin r => hu j (Nat.zero_le _)
      have hu_eq : u = fun j => Polynomial.X ^ d j := funext hd
      rw [hu_eq]
      by_cases hinj : Function.Injective d
      · let S0 : SubNat r := ⟨Finset.univ.image d, by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
        let emb := S0.1.orderEmbOfFin S0.2
        have hmem : ∀ j : Fin r, d j ∈ Set.range emb := fun j => by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem d (Finset.mem_univ j)
        let τfun : Fin r → Fin r := fun j => Classical.choose (hmem j)
        have hτspec : ∀ j, emb (τfun j) = d j := fun j => Classical.choose_spec (hmem j)
        have hτinj : Function.Injective τfun := fun a b h => hinj (by rw [← hτspec a, ← hτspec b, h])
        let τ : Equiv.Perm (Fin r) := Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτinj)
        have hd_eq : (fun j : Fin r => (Polynomial.X : R[X]) ^ d j) =
            (fun j : Fin r => (Polynomial.X : R[X]) ^ emb j) ∘ τ := funext fun j => congrArg (fun n : ℕ => (Polynomial.X : R[X]) ^ n) (hτspec j).symm
        rw [hd_eq, evalWedgeR_perm_cs _ τ, map_smul, evalWedgeR_X_pow, TtildeR_single, one_smul,
          TtildeBasis_eq_evalWedge hr S0, Finset.smul_sum]
        refine Finset.sum_bij (fun B _ => B.image τ.symm)
          (fun B hB => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            by rw [Finset.card_image_of_injective _ τ.symm.injective]; exact (Finset.mem_filter.mp hB).2⟩)
          (fun B₁ _ B₂ _ hEq => by ext j; have := Finset.ext_iff.mp hEq (τ.symm j); simpa [Finset.mem_image, τ.symm.injective.eq_iff] using this)
          (fun B' hB' => ⟨B'.image τ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            by rw [Finset.card_image_of_injective _ τ.injective]; exact (Finset.mem_filter.mp hB').2⟩, by ext j; simp [Finset.mem_image]⟩)
          (fun B _ => by
            rw [Finset.card_image_of_injective _ τ.symm.injective]
            simp only [Function.comp_apply]
            have hcomp : (fun j : Fin r => if j ∈ B.image τ.symm then Polynomial.X * (Polynomial.X ^ emb (τ j))
                else Polynomial.X ^ emb (τ j)) =
                (fun j : Fin r => (Polynomial.X : R[X]) ^ (emb j + if j ∈ B then 1 else 0)) ∘ τ := by
              funext j; dsimp only [Function.comp_apply]
              have hiff : j ∈ B.image τ.symm ↔ τ j ∈ B := by
                simp only [Finset.mem_image]
                exact ⟨fun ⟨a, ha, heq⟩ => by rw [← heq]; simpa using ha, fun h => ⟨τ j, h, by simp⟩⟩
              rw [if_congr hiff rfl rfl]; split_ifs <;> simp [pow_succ, mul_comm]
            rw [hcomp, evalWedgeR_perm_cs _ τ, map_smul, smul_comm])
      · -- Non-injective `d`: `d a = d b` with `a < b`. LHS = 0; on RHS pair `B` with `B.image (swap a b)` (opposite sign)!
        obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
        have hex : ∃ a b : Fin r, a < b ∧ d a = d b := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ⟨i, j, hlt, hij⟩
          · exact ⟨j, i, hgt, hij.symm⟩
        obtain ⟨a, b, hab, hdab⟩ := hex
        rw [evalWedgeR_dup_cs _ hab (congrArg (fun n : ℕ => (Polynomial.X : R[X]) ^ n) hdab), map_zero]
        symm
        let σ := Equiv.swap a b
        have hinv : ∀ B ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r),
            let fB := fun j : Fin r => if j ∈ B then Polynomial.X * (Polynomial.X : R[X]) ^ d j else Polynomial.X ^ d j
            let fσ := fun j : Fin r => if j ∈ B.image σ then Polynomial.X * (Polynomial.X : R[X]) ^ d j else Polynomial.X ^ d j
            evalWedgeR fσ = -(evalWedgeR fB) := fun B _ => by
          have hcomp : (fun j : Fin r => if j ∈ B.image σ then Polynomial.X * (Polynomial.X : R[X]) ^ d j else Polynomial.X ^ d j) =
              (fun j : Fin r => if j ∈ B then Polynomial.X * (Polynomial.X : R[X]) ^ d j else Polynomial.X ^ d j) ∘ σ := by
            funext t; dsimp only [Function.comp_apply]
            have hiff : t ∈ B.image σ ↔ σ t ∈ B := by
              simp only [Finset.mem_image]
              exact ⟨fun ⟨x, hx, heq⟩ => by rw [← heq]; simp [σ, hx], fun h => ⟨σ t, h, by simp [σ]⟩⟩
            have hdσ : d (σ t) = d t := by
              by_cases hta : t = a
              · subst hta; simp [σ, hdab]
              · by_cases htb : t = b
                · subst htb; simp [σ, hdab]
                · simp [σ, Equiv.swap_apply_of_ne_of_ne hta htb]
            rw [if_congr hiff rfl rfl, hdσ]
          dsimp only
          rw [hcomp, evalWedgeR_swap_cs _ (ne_of_lt hab)]
        -- Split the sum into `a ∈ B ↔ b ∈ B` (zero by `evalWedgeR_dup_cs`!) and `a ∈ B, b ∉ B` paired with `a ∉ B, b ∈ B`!
        let Sfull := (Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r)
        let S1 := Sfull.filter fun B => a ∈ B ∧ b ∉ B
        let S2 := Sfull.filter fun B => a ∉ B ∧ b ∈ B
        have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun B h1 h2 => (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
        rw [← Finset.sum_subset (Finset.union_subset (Finset.filter_subset (fun B => a ∈ B ∧ b ∉ B) Sfull)
          (Finset.filter_subset (fun B => a ∉ B ∧ b ∈ B) Sfull))]
        · rw [Finset.sum_union hdisj]
          have hpair : ∑ B ∈ S2, ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) •
                wedgeMonoR (r - 1 - B.card) (evalWedgeR fun j => if j ∈ B then (Polynomial.X : R[X]) * Polynomial.X ^ d j else Polynomial.X ^ d j) =
              -(∑ B ∈ S1, ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) •
                wedgeMonoR (r - 1 - B.card) (evalWedgeR fun j => if j ∈ B then (Polynomial.X : R[X]) * Polynomial.X ^ d j else Polynomial.X ^ d j)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun B _ => B.image σ) ?_ ?_ ?_ ?_
            · intro B hB
              have ⟨hBf, haB, hbB⟩ := Finset.mem_filter.mp hB
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
                by rw [Finset.card_image_of_injective _ σ.injective]; exact (Finset.mem_filter.mp hBf).2⟩, ?_, ?_⟩
              · exact Finset.mem_image.mpr ⟨b, hbB, by simp [σ]⟩
              · rintro hmem; obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hmem
                have hxa : x = a := σ.injective (by simpa [σ] using heq)
                exact haB (hxa ▸ hx)
            · intro B₁ _ B₂ _ hEq
              ext t; have := Finset.ext_iff.mp hEq (σ t); simpa [Finset.mem_image, σ.injective.eq_iff] using this
            · intro B hB
              have ⟨hBf, haB, hbB⟩ := Finset.mem_filter.mp hB
              refine ⟨B.image σ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
                by rw [Finset.card_image_of_injective _ σ.injective]; exact (Finset.mem_filter.mp hBf).2⟩, ?_, ?_⟩, ?_⟩
              · rintro hmem; obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hmem
                have hxb : x = b := σ.injective (by simpa [σ] using heq)
                exact hbB (hxb ▸ hx)
              · exact Finset.mem_image.mpr ⟨a, haB, by simp [σ]⟩
              · ext t; simp only [Finset.mem_image]; exact ⟨fun ⟨x, ⟨y, hy, hxy⟩, h⟩ => by rw [← hxy] at h; simp [σ] at h; exact h ▸ hy,
                  fun ht => ⟨σ t, ⟨t, ht, rfl⟩, by simp [σ]⟩⟩
            · intro B hB
              rw [Finset.card_image_of_injective _ σ.injective, hinv B (Finset.mem_filter.mp hB).1, map_neg, smul_neg, neg_neg]
          rw [hpair, add_neg_cancel]
        · intro B hB hnot
          have hsame : (a ∈ B ∧ b ∈ B) ∨ (a ∉ B ∧ b ∉ B) := by
            simp only [Finset.mem_union, Finset.mem_filter, hB, true_and, not_or] at hnot
            by_cases ha : a ∈ B <;> by_cases hb : b ∈ B <;> tauto
          have heq_ab : (if a ∈ B then Polynomial.X * (Polynomial.X : R[X]) ^ d a else Polynomial.X ^ d a) =
              (if b ∈ B then Polynomial.X * (Polynomial.X : R[X]) ^ d b else Polynomial.X ^ d b) := by
            rcases hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, hdab]
          rw [evalWedgeR_dup_cs _ hab heq_ab, map_zero, smul_zero]
    | succ m' ih =>
      intro hm u hu
      let idx : Fin r := ⟨m', by omega⟩
      have hrem : ∀ p : R[X],
          TtildeR r (evalWedgeR (Function.update u idx p)) =
            ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r),
              ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) •
                wedgeMonoR (r - 1 - B.card)
                  (evalWedgeR (fun j : Fin r => if j ∈ B then Polynomial.X * Function.update u idx p j
                    else Function.update u idx p j)) := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ =>
          rw [hew_add, map_add, hp₁, hp₂, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [← smul_add, ← map_add]
          congr 2
          by_cases hi : idx ∈ B
          · have h1 : ∀ q : R[X], (fun j : Fin r => if j ∈ B then Polynomial.X * Function.update u idx q j else Function.update u idx q j) =
                Function.update (fun j : Fin r => if j ∈ B then Polynomial.X * u j else u j) idx (Polynomial.X * q) := fun q => funext fun j => by
              by_cases hj : j = idx
              · subst hj; simp [hi]
              · simp [hj]
            rw [h1, h1, h1, mul_add, hew_add]
          · have h1 : ∀ q : R[X], (fun j : Fin r => if j ∈ B then Polynomial.X * Function.update u idx q j else Function.update u idx q j) =
                Function.update (fun j : Fin r => if j ∈ B then Polynomial.X * u j else u j) idx q := fun q => funext fun j => by
              by_cases hj : j = idx
              · subst hj; simp [hi]
              · simp [hj]
            rw [h1, h1, h1, hew_add]
        | monomial d c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, hew_smul, map_smul]
          have hbase := ih (by omega) (Function.update u idx (Polynomial.X ^ d)) fun j hj => by
            by_cases hje : j = idx
            · subst hje; exact ⟨d, by simp⟩
            · rw [Function.update_of_ne hje]; exact hu j (by have : j.1 ≠ m' := fun h => hje (Fin.ext h); omega)
          rw [hbase, Finset.smul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [smul_comm]; congr 1
          by_cases hi : idx ∈ B
          · have h1 : ∀ q : R[X], (fun j : Fin r => if j ∈ B then Polynomial.X * Function.update u idx q j else Function.update u idx q j) =
                Function.update (fun j : Fin r => if j ∈ B then Polynomial.X * u j else u j) idx (Polynomial.X * q) := fun q => funext fun j => by
              by_cases hj : j = idx
              · subst hj; simp [hi]
              · simp [hj]
            rw [h1, h1, mul_smul_comm, hew_smul, map_smul]
          · have h1 : ∀ q : R[X], (fun j : Fin r => if j ∈ B then Polynomial.X * Function.update u idx q j else Function.update u idx q j) =
                Function.update (fun j : Fin r => if j ∈ B then Polynomial.X * u j else u j) idx q := fun q => funext fun j => by
              by_cases hj : j = idx
              · subst hj; simp [hi]
              · simp [hj]
            rw [h1, h1, hew_smul, map_smul]
      simpa [Function.update_eq_self] using hrem (u idx)
  exact haux r (le_refl r) v fun j hj => absurd j.2 (not_lt_of_ge hj)

/-- **Theorem 3.13(2a) (Universal commutation `T̃_r ∘ D = D ∘ T̃_r` and invariance `D(K_r) ⊆ K_r`).** -/
theorem theorem_3_13_part2a_derivation {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) :
    (TtildeR (R := R) r).comp (extDerivR r) = (extDerivR (r + 1)).comp (TtildeR r) ∧
    ∀ ω ∈ LinearMap.ker (TtildeR (R := R) r), extDerivR r ω ∈ LinearMap.ker (TtildeR (R := R) r) := by
  have hcomm : (TtildeR (R := R) r).comp (extDerivR r) = (extDerivR (r + 1)).comp (TtildeR r) := by
    apply LinearMap.ext; intro ω
    induction ω using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [LinearMap.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
    | single S c =>
      simp only [LinearMap.comp_apply]
      rw [show Finsupp.single S c = c • Finsupp.single S 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
        map_smul, map_smul, map_smul, map_smul]
      congr 1
      let v : Fin r → R[X] := fun j => Polynomial.X ^ (S.1.orderEmbOfFin S.2 j)
      have hv : Finsupp.single S (1 : R) = evalWedgeR v := (evalWedgeR_X_pow S).symm
      rw [hv, extDerivR_evalWedge, map_sum, TtildeR_evalWedge hr v, map_sum]
      simp_rw [TtildeR_evalWedge hr, map_smul, extDerivR_wedgeMono, extDerivR_evalWedge, map_sum]
      -- Swap `∑ j` and `∑ B` on LHS!
      rw [Finset.sum_comm]
      -- Expand `(if j ∈ B then X * v j else v j).derivative` on RHS:
      -- splits into `v j` (for `j ∈ B`) + `(if j ∈ B then X * (v j)' else (v j)')`!
      have hderiv_split : ∀ (B : Finset (Fin r)) (j : Fin r),
          evalWedgeR (Function.update (fun i => if i ∈ B then Polynomial.X * v i else v i) j
            (Polynomial.derivative (if j ∈ B then Polynomial.X * v j else v j))) =
          evalWedgeR (fun i => if i ∈ B then Polynomial.X * Function.update v j (Polynomial.derivative (v j)) i
            else Function.update v j (Polynomial.derivative (v j)) i) +
          if j ∈ B then evalWedgeR (fun i => if i ∈ B.erase j then Polynomial.X * v i else v i) else 0 := by
        intro B j
        by_cases hj : j ∈ B
        · simp only [hj, ↓reduceIte]
          have hder : Polynomial.derivative (Polynomial.X * v j) = Polynomial.X * Polynomial.derivative (v j) + v j := by
            rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, add_comm]
          rw [hder]
          have hew_add : ∀ {k : ℕ} (u : Fin k → R[X]) (i : Fin k) (p q : R[X]),
              evalWedgeR (Function.update u i (p + q)) =
                evalWedgeR (Function.update u i p) + evalWedgeR (Function.update u i q) := by
            intro k; induction k with
            | zero => intro _ i; exact Fin.elim0 i
            | succ k ihk =>
              intro u i p q; cases i using Fin.cases with
              | zero =>
                change wedgePolyR (Function.update u 0 (p + q) 0) _ = wedgePolyR _ _ + wedgePolyR _ _
                simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _), wedgePolyR_add, LinearMap.add_apply]
              | succ i' =>
                change wedgePolyR (Function.update u i'.succ (p + q) 0) _ = wedgePolyR _ _ + wedgePolyR _ _
                simp only [Function.update_of_ne (Fin.succ_ne_zero i').symm]
                have hupd : ∀ f : R[X], (fun t : Fin k => Function.update u i'.succ f t.succ) =
                    Function.update (fun t => u t.succ) i' f := fun f => funext fun t => by
                  by_cases h : t = i'
                  · subst h; simp
                  · simp [h, Fin.succ_inj]
                rw [hupd, hupd, hupd, ihk (fun t => u t.succ) i' p q, map_add]
          rw [hew_add]
          congr 1
          · congr 1; funext i; by_cases hij : i = j
            · subst hij; simp [hj]
            · simp [hij]
          · congr 1; funext i; by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Finset.mem_erase]
        · simp only [hj, ↓reduceIte, add_zero]
          congr 1; funext i; by_cases hij : i = j
          · subst hij; simp [hj]
          · simp [hij]
      -- Substitute `hderiv_split` on RHS and cancel the matching `LHS` sum, leaving only the two boundary sums that cancel!
      let wB (B : Finset (Fin r)) : ExtPolyR R r :=
        evalWedgeR (fun i => if i ∈ B then Polynomial.X * v i else v i)
      let Slt := (Finset.univ : Finset (Fin r)).powerset.filter (fun B => B.card < r)
      have hrhs_split : ∑ B ∈ Slt, ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) •
            ((if 1 ≤ r - 1 - B.card then ((r - 1 - B.card : ℕ) : R) • wedgeMonoR (r - 1 - B.card - 1) (wB B) else 0) +
             ∑ j : Fin r, wedgeMonoR (r - 1 - B.card)
              (evalWedgeR (Function.update (fun i => if i ∈ B then Polynomial.X * v i else v i) j
                (Polynomial.derivative (if j ∈ B then Polynomial.X * v j else v j))))) =
          (∑ B ∈ Slt, ∑ j : Fin r, ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) •
            wedgeMonoR (r - 1 - B.card) (evalWedgeR fun i => if i ∈ B then Polynomial.X * Function.update v j (Polynomial.derivative (v j)) i
              else Function.update v j (Polynomial.derivative (v j)) i)) +
          ((∑ B ∈ Slt, ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) •
              if 1 ≤ r - 1 - B.card then ((r - 1 - B.card : ℕ) : R) • wedgeMonoR (r - 1 - B.card - 1) (wB B) else 0) +
           (∑ B ∈ Slt, ∑ j ∈ B, ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) •
              wedgeMonoR (r - 1 - B.card) (wB (B.erase j)))) := by
        simp_rw [hderiv_split, map_add, Finset.sum_add_distrib, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
        have hfilt : ∀ B : Finset (Fin r),
            ∑ j : Fin r, ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) •
              wedgeMonoR (r - 1 - B.card) (if j ∈ B then evalWedgeR (fun i => if i ∈ B.erase j then Polynomial.X * v i else v i) else 0) =
            ∑ j ∈ B, ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) • wedgeMonoR (r - 1 - B.card) (wB (B.erase j)) := fun B => by
          rw [← Finset.sum_subset (Finset.subset_univ B)]
          · exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]
          · intro j _ hj; rw [if_neg hj, map_zero, smul_zero]
        simp_rw [hfilt]; abel
      rw [hrhs_split]
      -- Prove the two residual sums cancel to `0` by reindexing `(B, j ∈ B)` to `(B' = B.erase j, j ∉ B')`!
      suffices hcancel : (∑ B ∈ Slt, ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) •
              if 1 ≤ r - 1 - B.card then ((r - 1 - B.card : ℕ) : R) • wedgeMonoR (r - 1 - B.card - 1) (wB B) else 0) +
            (∑ B ∈ Slt, ∑ j ∈ B, ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) •
              wedgeMonoR (r - 1 - B.card) (wB (B.erase j))) = 0 by
        rw [hcancel, add_zero]
      -- Reindex the second double sum over `B' ∈ Slt` with `B'.card + 1 < r` and `j ∈ univ \ B'`!
      have hre : ∑ B ∈ Slt, ∑ j ∈ B, ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) •
            wedgeMonoR (r - 1 - B.card) (wB (B.erase j)) =
          ∑ B' ∈ Slt.filter (fun B' => 1 ≤ r - 1 - B'.card),
            ∑ _j ∈ Finset.univ \ B', ((-1 : R) ^ (B'.card + 1) * ((r - 1 - B'.card : ℕ) : R)) •
              wedgeMonoR (r - 1 - B'.card - 1) (wB B') := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => (⟨p.1.erase p.2, p.2⟩ : Σ _ : Finset (Fin r), Fin r)) ?_ ?_ ?_ ?_
        · intro ⟨B, j⟩ hp
          have ⟨hBS, hjB⟩ := Finset.mem_sigma.mp hp
          have hBlt : B.card < r := (Finset.mem_filter.mp hBS).2
          have hce : (B.erase j).card = B.card - 1 := Finset.card_erase_of_mem hjB
          have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨j, hjB⟩
          refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩, ?_⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.notMem_erase j B⟩⟩
          · dsimp only; omega
          · dsimp only; omega
        · intro ⟨B₁, j₁⟩ h1 ⟨B₂, j₂⟩ h2 hEq
          have hj_eq : j₁ = j₂ := congrArg Sigma.snd hEq
          have he_eq : B₁.erase j₁ = B₂.erase j₂ := congrArg Sigma.fst hEq
          subst hj_eq
          have hB1 : j₁ ∈ B₁ := (Finset.mem_sigma.mp h1).2
          have hB2 : j₁ ∈ B₂ := (Finset.mem_sigma.mp h2).2
          exact Sigma.ext (by rw [← Finset.insert_erase hB1, ← Finset.insert_erase hB2, he_eq]) HEq.rfl
        · intro ⟨B', j⟩ hq
          have ⟨hB'f, hjs⟩ := Finset.mem_sigma.mp hq
          have hB'lt : 1 ≤ r - 1 - B'.card := (Finset.mem_filter.mp hB'f).2
          have hjnot : j ∉ B' := (Finset.mem_sdiff.mp hjs).2
          refine ⟨⟨insert j B', j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            by rw [Finset.card_insert_of_notMem hjnot]; omega⟩, Finset.mem_insert_self j B'⟩,
            Sigma.ext (Finset.erase_insert hjnot) HEq.rfl⟩
        · intro ⟨B, j⟩ hp
          have ⟨hBS, hjB⟩ := Finset.mem_sigma.mp hp
          have hBlt : B.card < r := (Finset.mem_filter.mp hBS).2
          have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨j, hjB⟩
          have hce : (B.erase j).card + 1 = B.card := Nat.sub_add_cancel hpos ▸ (Finset.card_erase_of_mem hjB ▸ rfl)
          have h1 : r - B.card = r - 1 - (B.erase j).card := by omega
          have h2 : r - 1 - B.card = r - 1 - (B.erase j).card - 1 := by omega
          dsimp only; rw [hce, h1, h2]
      rw [hre]
      simp_rw [smul_ite, smul_zero]
      rw [← Finset.sum_filter (p := fun B => 1 ≤ r - 1 - B.card) (s := Slt) (f := fun B =>
        ((-1 : R) ^ B.card * ((r - B.card : ℕ) : R)) • (((r - 1 - B.card : ℕ) : R) • wedgeMonoR (r - 1 - B.card - 1) (wB B)))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun B' hB' => ?_
      rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ B'), Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul R, smul_smul, smul_smul, ← add_smul]
      have h0 : (-1 : R) ^ B'.card * ((r - B'.card : ℕ) : R) * ((r - 1 - B'.card : ℕ) : R) +
          ((r - B'.card : ℕ) : R) * ((-1 : R) ^ (B'.card + 1) * ((r - 1 - B'.card : ℕ) : R)) = 0 := by
        rw [pow_succ]; ring
      rw [h0, zero_smul]
  refine ⟨hcomm, fun ω hω => ?_⟩
  rw [LinearMap.mem_ker] at hω ⊢
  have h := congrFun (congrArg DFunLike.coe hcomm) ω
  simp only [LinearMap.comp_apply] at h
  rw [h, hω, map_zero]

/-! ## Section 2: Top-Exponent Recurrence, Descent, and Shuffle-Commutator (Theorem 3.13(2b)) -/

/-- Express `Ttilde1R r (evalWedgeR v)` via `evalWedgeR` over all `B ⊆ Fin r`. -/
lemma Ttilde1Basis_eq_evalWedge {R : Type*} [CommRing R] (r : ℕ) (S : SubNat r) :
    Ttilde1Basis (R := R) r S =
      ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset,
        ((-1 : R) ^ B.card * ((r + 1 - B.card : ℕ) : R)) •
          wedgeMonoR (r - B.card)
            (evalWedgeR (fun j : Fin r =>
              Polynomial.X ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0))) := by
  unfold Ttilde1Basis
  let emb := S.1.orderEmbOfFin S.2
  refine Finset.sum_bij (fun A _ => Finset.univ.filter fun j : Fin r => emb j ∈ A)
    (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_ ?_ ?_
  · intro A₁ hA₁ A₂ hA₂ hEq
    have hS1 : A₁ ⊆ S.1 := Finset.mem_powerset.mp hA₁
    have hS2 : A₂ ⊆ S.1 := Finset.mem_powerset.mp hA₂
    ext x
    by_cases hxS : x ∈ S.1
    · have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hxS
      obtain ⟨j, rfl⟩ := hmem
      have := Finset.ext_iff.mp hEq j
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
    · exact ⟨fun h => absurd (hS1 h) hxS, fun h => absurd (hS2 h) hxS⟩
  · intro B _
    refine ⟨B.image emb, Finset.mem_powerset.mpr fun x hx => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.orderEmbOfFin_mem S.1 S.2 j, ?_⟩
    ext j; simp [emb.injective.eq_iff]
  · intro A hA
    have hAS : A ⊆ S.1 := Finset.mem_powerset.mp hA
    let B := Finset.univ.filter fun j : Fin r => emb j ∈ A
    have hBcard : B.card = A.card := by
      have himg : B.image emb = A := by
        ext x; simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj, h⟩ => h ▸ hj, fun hxA => by
          have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hAS hxA
          obtain ⟨j, rfl⟩ := hmem; exact ⟨j, hxA, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ emb.injective, himg]
    rw [hBcard]; congr 1
    -- Match `shiftSubset S A` with `evalWedgeR (fun j => X^(emb j + 1_{j ∈ B}))` (same proof as `TtildeBasis_eq_evalWedge`)!
    let f : Fin r → ℕ := fun j => emb j + if j ∈ B then 1 else 0
    have hmono : Monotone f := fun a b hab => by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hlt' : emb a < emb b := emb.strictMono hlt
        dsimp only [f]; split_ifs <;> omega
    have himg_eq : Finset.univ.image f = S.1.image (fun x => if x ∈ A then x + 1 else x) := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, f, B, Finset.mem_filter]
      exact ⟨fun ⟨j, h⟩ => ⟨emb j, Finset.orderEmbOfFin_mem S.1 S.2 j, by split_ifs at h ⊢ <;> omega⟩,
             fun ⟨x, hxS, h⟩ => by
               have hm : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hxS
               obtain ⟨j, rfl⟩ := hm; exact ⟨j, by split_ifs at h ⊢ <;> omega⟩⟩
    unfold shiftSubset
    dsimp only
    by_cases hcard : (S.1.image (fun x => if x ∈ A then x + 1 else x)).card = r
    · rw [dif_pos hcard]
      have hinj : Function.Injective f := by
        have hc : (Finset.univ.image f).card = (Finset.univ : Finset (Fin r)).card := by
          rw [himg_eq, hcard, Finset.card_univ, Fintype.card_fin]
        exact fun a b hab => Finset.injOn_of_card_image_eq hc (Finset.mem_univ a) (Finset.mem_univ b) hab
      have hsm : StrictMono f := hmono.strictMono_of_injective hinj
      let S' : SubNat r := ⟨S.1.image (fun x => if x ∈ A then x + 1 else x), hcard⟩
      have hord : ∀ j : Fin r, S'.1.orderEmbOfFin S'.2 j = f j := fun j =>
        (congrFun (Finset.orderEmbOfFin_unique S'.2 (fun j => by dsimp only [S']; rw [← himg_eq]; exact Finset.mem_image_of_mem f (Finset.mem_univ j)) hsm) j).symm
      have hew : evalWedgeR (R := R) (fun j : Fin r => Polynomial.X ^ f j) = Finsupp.single S' 1 := by
        simpa only [hord] using evalWedgeR_X_pow (R := R) S'
      rw [hew, wedgeMonoR_single, one_smul]
    · rw [dif_neg hcard]
      have hnot_inj : ¬ Function.Injective f := fun hinj => hcard (by
        rw [← himg_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
      obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnot_inj
      have hew0 : evalWedgeR (R := R) (fun t : Fin r => Polynomial.X ^ f t) = 0 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact evalWedgeR_dup_cs _ hlt (congrArg (fun n : ℕ => (Polynomial.X : R[X]) ^ n) hij)
        · exact evalWedgeR_dup_cs _ hgt (congrArg (fun n : ℕ => (Polynomial.X : R[X]) ^ n) hij.symm)
      rw [hew0, map_zero]

/-- **Theorem 3.13(2b-i) (Exact top-exponent recurrence for all `r ≥ 1`, `M : ℕ`, and `η : ExtPolyR R r`).** -/
theorem theorem_3_13_part2b_top_exp {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (M : ℕ)
    (η : ExtPolyR R r) :
    TtildeR (R := R) (r + 1) (wedgeMonoR M η) =
      wedgeMonoR (M + 1) (TtildeR r η) - wedgeMonoR M (Ttilde1R r η) := by
  induction η using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, map_add, map_add]; abel
  | single S c =>
    have h2 : Finsupp.single S c = c • Finsupp.single S (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h2, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    let v : Fin r → R[X] := fun j => Polynomial.X ^ (S.1.orderEmbOfFin S.2 j)
    have hS : Finsupp.single S (1 : R) = evalWedgeR v := (evalWedgeR_X_pow S).symm
    have hcons : wedgeMonoR (R := R) M (Finsupp.single S 1) = evalWedgeR (Fin.cons (Polynomial.X ^ M) v) := by
      rw [hS]; change wedgeMonoR M (evalWedgeR v) = wedgePolyR (Polynomial.X ^ M) (evalWedgeR v)
      rw [wedgePolyR_X_pow]
    rw [hcons, TtildeR_evalWedge (by omega : 1 ≤ r + 1)]
    -- Split `B ⊆ Fin (r + 1)` (`|B| < r + 1`) on `0 ∈ B` vs `0 ∉ B`!
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun B : Finset (Fin (r + 1)) => (0 : Fin (r + 1)) ∈ B),
      sub_eq_add_neg]
    congr 1
    · -- Case `0 ∈ B`: matches `+ wedgeMonoR (M + 1) (TtildeBasis r S)`!
      rw [TtildeR_single, one_smul, TtildeBasis_eq_evalWedge hr S, map_sum]
      refine Finset.sum_bij (fun B _ => Finset.univ.filter fun j : Fin r => j.succ ∈ B) ?_ ?_ ?_ ?_
      · intro B hB
        have ⟨hB1, h0B⟩ := Finset.mem_filter.mp hB
        have hBlt : B.card < r + 1 := (Finset.mem_filter.mp hB1).2
        have hcard_eq : (Finset.univ.filter fun j : Fin r => j.succ ∈ B).card = B.card - 1 := by
          have himg : (Finset.univ.filter fun j : Fin r => j.succ ∈ B).map (Fin.succEmb r) = B.erase 0 := by
            ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.succEmb, Function.Embedding.coeFn_mk, Finset.mem_erase]
            cases x using Fin.cases with
            | zero => simp [Fin.succ_ne_zero]
            | succ j => exact ⟨fun ⟨t, ht, h⟩ => ⟨Fin.succ_ne_zero _, (Fin.succ_injective r h) ▸ ht⟩, fun ⟨_, hj⟩ => ⟨j, hj, rfl⟩⟩
          rw [← Finset.card_map (Fin.succEmb r), himg, Finset.card_erase_of_mem h0B]
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        dsimp only; omega
      · intro B₁ h1 B₂ h2 hEq
        have h01 : (0 : Fin (r + 1)) ∈ B₁ := (Finset.mem_filter.mp h1).2
        have h02 : (0 : Fin (r + 1)) ∈ B₂ := (Finset.mem_filter.mp h2).2
        ext x; cases x using Fin.cases with
        | zero => simp [h01, h02]
        | succ j => have := Finset.ext_iff.mp hEq j; simpa using this
      · intro B' hB'
        have hB'lt : B'.card < r := (Finset.mem_filter.mp hB').2
        refine ⟨insert 0 (B'.map (Fin.succEmb r)),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            by rw [Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]), Finset.card_map]; omega⟩,
            Finset.mem_insert_self _ _⟩, ?_⟩
        ext j; simp [Fin.succ_ne_zero]
      · intro B hB
        have ⟨hB1, h0B⟩ := Finset.mem_filter.mp hB
        have hBlt : B.card < r + 1 := (Finset.mem_filter.mp hB1).2
        let B' := Finset.univ.filter fun j : Fin r => j.succ ∈ B
        have hcard : B.card = B'.card + 1 := by
          have himg : B'.map (Fin.succEmb r) = B.erase 0 := by
            ext x; simp only [B', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.succEmb, Function.Embedding.coeFn_mk, Finset.mem_erase]
            cases x using Fin.cases with
            | zero => simp [Fin.succ_ne_zero]
            | succ j => exact ⟨fun ⟨t, ht, h⟩ => ⟨Fin.succ_ne_zero _, (Fin.succ_injective r h) ▸ ht⟩, fun ⟨_, hj⟩ => ⟨j, hj, rfl⟩⟩
          have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0B⟩
          rw [← Finset.card_map (Fin.succEmb r), himg, Finset.card_erase_of_mem h0B]; omega
        have hew : evalWedgeR (fun j : Fin (r + 1) =>
              if j ∈ B then Polynomial.X * Fin.cons (α := fun _ => R[X]) (Polynomial.X ^ M) v j
              else Fin.cons (α := fun _ => R[X]) (Polynomial.X ^ M) v j) =
            wedgeMonoR (M + 1) (evalWedgeR fun j : Fin r =>
              (Polynomial.X : R[X]) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B' then 1 else 0)) := by
          change wedgePolyR (if (0 : Fin (r + 1)) ∈ B then Polynomial.X * Polynomial.X ^ M else Polynomial.X ^ M) _ = _
          rw [if_pos h0B, ← pow_succ', wedgePolyR_X_pow]
          congr 1; congr 1; funext j; simp only [B', Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_succ, v]
          split_ifs <;> simp [pow_succ, mul_comm]
        rw [hew, wedgeMonoR_anticomm, hcard, show r + 1 - (B'.card + 1) = r - B'.card by omega,
          show r + 1 - 1 - (B'.card + 1) = r - 1 - B'.card by omega, map_smul, pow_succ, smul_neg, ← neg_smul]
        congr 1; ring
    · -- Case `0 ∉ B`: matches `- wedgeMonoR M (Ttilde1Basis r S)`!
      rw [Ttilde1R_single, one_smul, Ttilde1Basis_eq_evalWedge r S, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun B _ => Finset.univ.filter fun j : Fin r => j.succ ∈ B)
        (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_ ?_ ?_
      · intro B₁ h1 B₂ h2 hEq
        have h01 : (0 : Fin (r + 1)) ∉ B₁ := (Finset.mem_filter.mp h1).2
        have h02 : (0 : Fin (r + 1)) ∉ B₂ := (Finset.mem_filter.mp h2).2
        ext x; cases x using Fin.cases with
        | zero => simp [h01, h02]
        | succ j => have := Finset.ext_iff.mp hEq j; simpa using this
      · intro B' _
        have hle : B'.card ≤ r := (Finset.card_le_univ B').trans (by simp)
        refine ⟨B'.map (Fin.succEmb r),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            by rw [Finset.card_map]; omega⟩, by simp [Fin.succ_ne_zero]⟩, ?_⟩
        ext j; simp
      · intro B hB
        have h0B : (0 : Fin (r + 1)) ∉ B := (Finset.mem_filter.mp hB).2
        let B' := Finset.univ.filter fun j : Fin r => j.succ ∈ B
        have hcard : B.card = B'.card := by
          have himg : B'.map (Fin.succEmb r) = B := by
            ext x; simp only [B', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.succEmb, Function.Embedding.coeFn_mk]
            cases x using Fin.cases with
            | zero => simp [h0B, Fin.succ_ne_zero]
            | succ j => exact ⟨fun ⟨t, ht, h⟩ => (Fin.succ_injective r h) ▸ ht, fun hj => ⟨j, hj, rfl⟩⟩
          rw [← Finset.card_map (Fin.succEmb r), himg]
        have hew : evalWedgeR (fun j : Fin (r + 1) =>
              if j ∈ B then Polynomial.X * Fin.cons (α := fun _ => R[X]) (Polynomial.X ^ M) v j
              else Fin.cons (α := fun _ => R[X]) (Polynomial.X ^ M) v j) =
            wedgeMonoR M (evalWedgeR fun j : Fin r =>
              (Polynomial.X : R[X]) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B' then 1 else 0)) := by
          change wedgePolyR (if (0 : Fin (r + 1)) ∈ B then Polynomial.X * Polynomial.X ^ M else Polynomial.X ^ M) _ = _
          rw [if_neg h0B, wedgePolyR_X_pow]
          congr 1; congr 1; funext j; simp only [B', Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_succ, v]
          split_ifs <;> simp [pow_succ, mul_comm]
        rw [hew, wedgeMonoR_anticomm, hcard, show r + 1 - 1 - B'.card = r - B'.card by omega,
          map_smul, smul_neg]

/-- **Theorem 3.13(2b-ii) (Leading-term descent `η_0 ∈ ker(T̃_r)` for all `r ≥ 1` and `M ≥ r + 1`).** -/
theorem theorem_3_13_part2b_descent {R : Type*} [CommRing R] {r M : ℕ} (hr : 1 ≤ r) (hMr : r + 1 ≤ M)
    (η₀ : ExtPolyR R r) (ω_low : ExtPolyR R (r + 1))
    (hη_lt : ∀ S ∈ η₀.support, ∀ x ∈ S.1, x < M)
    (hlow_lt : ∀ S ∈ ω_low.support, ∀ x ∈ S.1, x < M)
    (hker : TtildeR (R := R) (r + 1) (wedgeMonoR M η₀ + ω_low) = 0) :
    TtildeR (R := R) r η₀ = 0 := by
  -- Helper: any output basis element of `TtildeR k` on inputs `< M` (with `k ≤ M`) has all elements `≤ M`!
  have hT_le : ∀ {k : ℕ} (hk : k ≤ M) (u : ExtPolyR R k),
      (∀ S ∈ u.support, ∀ x ∈ S.1, x < M) →
      ∀ T ∈ (TtildeR (R := R) k u).support, ∀ x ∈ T.1, x ≤ M := by
    intro k hk u hu T hT
    have hsum : TtildeR (R := R) k u = ∑ S ∈ u.support, u S • TtildeBasis k S := by
      conv_lhs => rw [← Finsupp.sum_single u, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun S _ => by rw [TtildeR_single]
    rw [hsum] at hT
    obtain ⟨S, hS, hTS⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hT)
    have hTB := Finsupp.support_smul hTS
    unfold TtildeBasis at hTB
    split_ifs at hTB with hk0
    · simp at hTB
    · obtain ⟨A, _, hTA⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hTB)
      have hTA' := Finsupp.support_smul hTA
      cases hsh : shiftSubset S A with
      | none => rw [hsh] at hTA'; simp at hTA'
      | some S' =>
        rw [hsh] at hTA'
        obtain ⟨_, hTeq⟩ := mem_support_wedgeMonoBasis hTA'
        have hS'_def := shiftSubset_some_val hsh
        intro x hx; rw [hTeq] at hx
        rcases Finset.mem_insert.mp hx with rfl | hxS'
        · omega
        · rw [hS'_def] at hxS'; obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hxS'
          have := hu S hS y hyS; split_ifs <;> omega
  have hT1_le : ∀ T ∈ (Ttilde1R (R := R) r η₀).support, ∀ x ∈ T.1, x ≤ M := by
    intro T hT
    have hsum : Ttilde1R (R := R) r η₀ = ∑ S ∈ η₀.support, η₀ S • Ttilde1Basis r S := by
      conv_lhs => rw [← Finsupp.sum_single η₀, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun S _ => by rw [Ttilde1R_single]
    rw [hsum] at hT
    obtain ⟨S, hS, hTS⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hT)
    have hTB := Finsupp.support_smul hTS
    unfold Ttilde1Basis at hTB
    obtain ⟨A, _, hTA⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hTB)
    have hTA' := Finsupp.support_smul hTA
    cases hsh : shiftSubset S A with
    | none => rw [hsh] at hTA'; simp at hTA'
    | some S' =>
      rw [hsh] at hTA'
      obtain ⟨_, hTeq⟩ := mem_support_wedgeMonoBasis hTA'
      have hS'_def := shiftSubset_some_val hsh
      intro x hx; rw [hTeq] at hx
      rcases Finset.mem_insert.mp hx with rfl | hxS'
      · omega
      · rw [hS'_def] at hxS'; obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hxS'
        have := hη_lt S hS y hyS; split_ifs <;> omega
  have hwedge_le : ∀ T ∈ (wedgeMonoR (R := R) M (Ttilde1R r η₀)).support, ∀ x ∈ T.1, x ≤ M := by
    intro T hT
    have hsum : wedgeMonoR (R := R) M (Ttilde1R r η₀) =
        ∑ S ∈ (Ttilde1R r η₀).support, (Ttilde1R r η₀ S) • wedgeMonoBasis M S := by
      conv_lhs => rw [← Finsupp.sum_single (Ttilde1R r η₀), Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun S _ => by rw [wedgeMonoR_single]
    rw [hsum] at hT
    obtain ⟨S, hS, hTS⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hT)
    have hWB := Finsupp.support_smul hTS
    obtain ⟨_, hTeq⟩ := mem_support_wedgeMonoBasis hWB
    intro x hx; rw [hTeq] at hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact le_rfl
    · exact hT1_le S hS x hxS
  -- Evaluate `hker` at `T_M := insert (M + 1) U` for any `U : SubNat (r + 1)` with all elements `≤ M`!
  rw [map_add, theorem_3_13_part2b_top_exp hr M η₀] at hker
  ext U
  by_cases hUle : ∀ x ∈ U.1, x ≤ M
  · have hnot : M + 1 ∉ U.1 := fun hm => by have := hUle (M + 1) hm; omega
    let TM : SubNat (r + 2) := ⟨insert (M + 1) U.1, by rw [Finset.card_insert_of_notMem hnot, U.2]⟩
    have h0 := congrArg (fun f : ExtPolyR R (r + 2) => f TM) hker
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.zero_apply] at h0
    have hlow0 : TtildeR (R := R) (r + 1) ω_low TM = 0 := by
      by_contra hne
      have := hT_le hMr ω_low hlow_lt TM (Finsupp.mem_support_iff.mpr hne) (M + 1) (Finset.mem_insert_self _ _)
      omega
    have hw10 : wedgeMonoR (R := R) M (Ttilde1R r η₀) TM = 0 := by
      by_contra hne
      have := hwedge_le TM (Finsupp.mem_support_iff.mpr hne) (M + 1) (Finset.mem_insert_self _ _)
      omega
    rw [hlow0, hw10, sub_zero, add_zero] at h0
    -- Compute `wedgeMonoR (M + 1) (TtildeR r η₀) TM = (-1)^(r + 1) * (TtildeR r η₀ U)`!
    have hcoeff : wedgeMonoR (R := R) (M + 1) (TtildeR r η₀) TM = (-1 : R) ^ (r + 1) * (TtildeR r η₀ U) := by
      have hsum : wedgeMonoR (R := R) (M + 1) (TtildeR r η₀) =
          ∑ S ∈ (TtildeR r η₀).support, (TtildeR r η₀ S) • wedgeMonoBasis (M + 1) S := by
        conv_lhs => rw [← Finsupp.sum_single (TtildeR r η₀), Finsupp.sum, map_sum]
        exact Finset.sum_congr rfl fun S _ => by rw [wedgeMonoR_single]
      rw [hsum, Finsupp.finset_sum_apply]
      by_cases hUsupp : U ∈ (TtildeR r η₀).support
      · rw [Finset.sum_eq_single U]
        · simp only [Finsupp.smul_apply, smul_eq_mul, wedgeMonoBasis, dif_pos hnot]
          have hflt : U.1.filter (· < M + 1) = U.1 := Finset.filter_true_of_mem fun x hx => by have := hUle x hx; omega
          change TtildeR r η₀ U * ((-1 : R) ^ (U.1.filter (· < M + 1)).card * Finsupp.single TM (1 : R) TM) = _
          rw [Finsupp.single_eq_same, hflt, U.2, mul_one, mul_comm]
        · intro S hS hne
          have hS_not : M + 1 ∉ S.1 := fun hm => by have := hT_le (by omega) η₀ hη_lt S hS (M + 1) hm; omega
          simp only [Finsupp.smul_apply, smul_eq_mul, wedgeMonoBasis, dif_pos hS_not]
          have hTne : (⟨insert (M + 1) S.1, by rw [Finset.card_insert_of_notMem hS_not, S.2]⟩ : SubNat (r + 2)) ≠ TM := fun h => by
            apply hne; apply Subtype.ext
            have h1 := congrArg (fun Z : SubNat (r + 2) => Z.1.erase (M + 1)) h
            dsimp only [TM] at h1; rwa [Finset.erase_insert hS_not, Finset.erase_insert hnot] at h1
          rw [Finsupp.single_eq_of_ne hTne.symm, mul_zero, mul_zero]
        · intro h; exact absurd hUsupp h
      · rw [Finsupp.notMem_support_iff.mp hUsupp, mul_zero]
        refine Finset.sum_eq_zero fun S hS => ?_
        have hS_not : M + 1 ∉ S.1 := fun hm => by have := hT_le (by omega) η₀ hη_lt S hS (M + 1) hm; omega
        have hne : S ≠ U := fun h => hUsupp (h ▸ hS)
        simp only [Finsupp.smul_apply, smul_eq_mul, wedgeMonoBasis, dif_pos hS_not]
        have hTne : (⟨insert (M + 1) S.1, by rw [Finset.card_insert_of_notMem hS_not, S.2]⟩ : SubNat (r + 2)) ≠ TM := fun h => by
          apply hne; apply Subtype.ext
          have h1 := congrArg (fun Z : SubNat (r + 2) => Z.1.erase (M + 1)) h
          dsimp only [TM] at h1; rwa [Finset.erase_insert hS_not, Finset.erase_insert hnot] at h1
        rw [Finsupp.single_eq_of_ne hTne.symm, mul_zero, mul_zero]
    rw [hcoeff] at h0
    have hmul := congrArg (fun z : R => (-1 : R) ^ (r + 1) * z) h0
    dsimp only at hmul
    have hsq : (-1 : R) ^ (r + 1) * (-1 : R) ^ (r + 1) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [← mul_assoc, hsq, one_mul, mul_zero] at hmul
    exact hmul
  · by_contra hne
    exact hUle (hT_le (by omega) η₀ hη_lt U (Finsupp.mem_support_iff.mpr hne))

/-- **Theorem 3.13(2b-iii) (Shuffle-commutator identity for `T̃_r^{[1]}` on distinct nodes).** -/
theorem theorem_3_13_part2b_shuf_comm {r : ℕ} (hr : 1 ≤ r) (ω : ExtPoly r)
    {x : Fin (r + 1) → ℂ} (hx : Function.Injective x) :
    let V := fun (k : ℕ) (z : Fin k → ℂ) => ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (z i - z j)
    let f_val := fun a : Fin (r + 1) => MvPolynomial.eval (x ∘ a.succAbove) (altPoly r ω) / V r (x ∘ a.succAbove)
    MvPolynomial.eval x (altPoly (r + 1) (Ttilde1 r ω)) / V (r + 1) x =
      (∑ i : Fin (r + 1), x i) * (∑ a : Fin (r + 1), (∑ b ∈ Finset.univ.erase a, (x a - x b)⁻¹) * f_val a) -
      (∑ a : Fin (r + 1), (∑ b ∈ Finset.univ.erase a, (x a - x b)⁻¹) * ((∑ j : Fin r, x (a.succAbove j)) * f_val a)) +
      ∑ a : Fin (r + 1), f_val a := by
  intro V f_val
  have _ := hr
  -- First prove the polynomial numerator identity `eval x (altPoly (r+1) (Ttilde1 r ω)) = ∑ a, (-1)^a * (x a * P_a'(x a) + P_a(x a)) * eval (x ∘ a.succAbove) (altPoly r ω)`!
  have hnum : MvPolynomial.eval x (altPoly (r + 1) (Ttilde1 r ω)) =
      ∑ a : Fin (r + 1), (-1 : ℂ) ^ a.1 *
        (x a * (Polynomial.derivative (∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (x b)))).eval (x a) +
          (∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (x b))).eval (x a)) *
        MvPolynomial.eval (x ∘ a.succAbove) (altPoly r ω) := by
    have hpoly_coeff : ∀ (t : ℂ) (y : Fin r → ℂ),
        ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset,
          (-1 : ℂ) ^ B.card * ((r + 1 - B.card : ℕ) : ℂ) * t ^ (r - B.card) * (∏ j ∈ B, y j) =
        t * (Polynomial.derivative (∏ j : Fin r, (Polynomial.X - Polynomial.C (y j)))).eval t +
          (∏ j : Fin r, (Polynomial.X - Polynomial.C (y j))).eval t := by
      intro t y
      let P : ℂ[X] := ∏ j : Fin r, (Polynomial.X - Polynomial.C (y j))
      have hXP_deriv : (Polynomial.derivative (Polynomial.X * P)).eval t = t * P.derivative.eval t + P.eval t := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_X, add_comm]
      rw [← hXP_deriv]
      have hP_exp : P = ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset,
          Polynomial.C ((-1 : ℂ) ^ B.card * ∏ j ∈ B, y j) * Polynomial.X ^ (r - B.card) := by
        have h1 : P = ∏ j : Fin r, (Polynomial.C (-y j) + Polynomial.X) :=
          Finset.prod_congr rfl fun j _ => by simp [sub_eq_add_neg, add_comm]
        rw [h1, Finset.prod_add]
        refine Finset.sum_congr rfl fun B _ => ?_
        have hX : ∏ _j ∈ Finset.univ \ B, (Polynomial.X : ℂ[X]) = Polynomial.X ^ (r - B.card) := by
          rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
        have hY : ∏ j ∈ B, Polynomial.C (-y j) = Polynomial.C ((-1 : ℂ) ^ B.card * ∏ j ∈ B, y j) := by
          rw [← map_prod]; congr 1
          rw [show (-1 : ℂ) ^ B.card = ∏ _j ∈ B, (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => by ring
        rw [hX, hY]
      have hXP : Polynomial.X * P = ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset,
          Polynomial.C ((-1 : ℂ) ^ B.card * ∏ j ∈ B, y j) * Polynomial.X ^ (r + 1 - B.card) := by
        rw [hP_exp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        have hle : B.card ≤ r := (Finset.card_le_univ B).trans (by simp)
        rw [← mul_assoc, mul_comm Polynomial.X, mul_assoc, ← pow_succ', show r - B.card + 1 = r + 1 - B.card by omega]
      rw [hXP, map_sum, Polynomial.eval_finset_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      have hle : B.card ≤ r := (Finset.card_le_univ B).trans (by simp)
      rw [Polynomial.derivative_C_mul_X_pow]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        show r + 1 - B.card - 1 = r - B.card by omega]
      ring
    -- Expand `ω` over basis `S` using `Ttilde1Basis_eq_evalWedge` and Pieri identity!
    induction ω using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw =>
      simp only [map_add, hu, hw, mul_add, Finset.sum_add_distrib]
    | single S c =>
      rw [Ttilde1R_single, map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        altPoly_single, MvPolynomial.smul_eq_C_mul, Ttilde1Basis_eq_evalWedge r S, map_sum, map_sum]
      simp_rw [map_mul, MvPolynomial.eval_C]
      have hlhs : ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset,
            MvPolynomial.eval x (altPoly (r + 1)
              (((-1 : ℂ) ^ B.card * ((r + 1 - B.card : ℕ) : ℂ)) •
                wedgeMonoR (r - B.card)
                  (evalWedgeR fun j : Fin r => Polynomial.X ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)))) =
          ∑ a : Fin (r + 1), (-1 : ℂ) ^ a.1 *
            (∑ B ∈ (Finset.univ : Finset (Fin r)).powerset,
              (-1 : ℂ) ^ B.card * ((r + 1 - B.card : ℕ) : ℂ) * (x a) ^ (r - B.card) *
                (∏ j ∈ B, x (a.succAbove j))) *
            MvPolynomial.eval (x ∘ a.succAbove) (altBasisPoly r S) := by
        have hterm : ∀ B ∈ (Finset.univ : Finset (Fin r)).powerset,
            MvPolynomial.eval x (altPoly (r + 1)
              (((-1 : ℂ) ^ B.card * ((r + 1 - B.card : ℕ) : ℂ)) •
                wedgeMonoR (r - B.card)
                  (evalWedgeR fun j : Fin r => Polynomial.X ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)))) =
            ∑ a : Fin (r + 1), (-1 : ℂ) ^ a.1 *
              ((-1 : ℂ) ^ B.card * ((r + 1 - B.card : ℕ) : ℂ) * (x a) ^ (r - B.card)) *
              (Matrix.of fun i j : Fin r => (x (a.succAbove i)) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)).det := by
          intro B _
          rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
          have hw : wedgeMonoR (r - B.card)
              (evalWedgeR fun j : Fin r => (Polynomial.X : ℂ[X]) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)) =
              evalWedgeR (Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ (r - B.card))
                fun j : Fin r => Polynomial.X ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)) := by
            simp [evalWedgeR, wedgePolyR_X_pow]
          rw [hw, altPoly_evalWedge_eval, Matrix.det_succ_column_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hsubM : (Matrix.of fun i j : Fin (r + 1) =>
                (Fin.cons (α := fun _ => ℂ[X]) (Polynomial.X ^ (r - B.card))
                  (fun t : Fin r => (Polynomial.X : ℂ[X]) ^ (S.1.orderEmbOfFin S.2 t + if t ∈ B then 1 else 0)) j).eval (x i)).submatrix
                a.succAbove Fin.succ =
              Matrix.of fun i j : Fin r => (x (a.succAbove i)) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0) := by
            ext i j; simp
          rw [hsubM]; simp; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        let y : Fin r → ℂ := x ∘ a.succAbove
        -- Same Pieri identity for ALL `0 ≤ k ≤ r`:
        have hpieri : ∀ k : ℕ,
            ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k,
              (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)).det =
            (∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k, ∏ j ∈ B, y j) *
              (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).det := by
          intro k
          let M_poly : Matrix (Fin r) (Fin r) ℂ[X] :=
            Matrix.of fun i j => (1 + Polynomial.C (y i) * Polynomial.X) * Polynomial.C ((y i) ^ (S.1.orderEmbOfFin S.2 j))
          have hrow : M_poly.det = (∏ i : Fin r, (1 + Polynomial.C (y i) * Polynomial.X)) *
              Polynomial.C (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).det := by
            have hfac : M_poly = Matrix.diagonal (fun i => 1 + Polynomial.C (y i) * Polynomial.X) *
                (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).map Polynomial.C := by
              ext i j; simp [M_poly, Matrix.diagonal_mul]
            rw [hfac, Matrix.det_mul, Matrix.det_diagonal]; congr 1
            exact (Polynomial.C.map_det _).symm
          have hcol : M_poly.det = ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset,
              Polynomial.C (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)).det *
                Polynomial.X ^ B.card := by
            rw [Matrix.det_apply]
            have hterm_σ : ∀ σ : Equiv.Perm (Fin r),
                ∏ j : Fin r, M_poly (σ j) j =
                  ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset,
                    Polynomial.C (∏ j : Fin r, (y (σ j)) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)) *
                      Polynomial.X ^ B.card := fun σ => by
              have h1 : ∀ j : Fin r, M_poly (σ j) j =
                  Polynomial.C ((y (σ j)) ^ (S.1.orderEmbOfFin S.2 j + 1)) * Polynomial.X +
                    Polynomial.C ((y (σ j)) ^ (S.1.orderEmbOfFin S.2 j)) := fun j => by
                simp only [M_poly, Matrix.of_apply, pow_succ, map_mul]; ring
              simp_rw [h1, Finset.prod_add]
              refine Finset.sum_congr rfl fun B _ => ?_
              have hX : ∏ j ∈ B, (Polynomial.C ((y (σ j)) ^ (S.1.orderEmbOfFin S.2 j + 1)) * Polynomial.X) =
                  Polynomial.C (∏ j ∈ B, (y (σ j)) ^ (S.1.orderEmbOfFin S.2 j + 1)) * Polynomial.X ^ B.card := by
                rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const]
              have hY : ∏ j ∈ Finset.univ \ B, Polynomial.C ((y (σ j)) ^ (S.1.orderEmbOfFin S.2 j)) =
                  Polynomial.C (∏ j ∈ Finset.univ \ B, (y (σ j)) ^ (S.1.orderEmbOfFin S.2 j)) := by rw [map_prod]
              rw [hX, hY, mul_right_comm, ← map_mul]; congr 1; congr 1
              conv_rhs => rw [← Finset.prod_sdiff (Finset.subset_univ B), mul_comm]
              congr 1
              · exact Finset.prod_congr rfl fun j hj => by rw [if_pos hj]
              · exact Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.mem_sdiff.mp hj).2, add_zero]
            simp_rw [hterm_σ, Finset.smul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [Matrix.det_apply, map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun σ _ => by
              simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, mul_assoc]
          have hprod_exp : ∏ i : Fin r, (1 + Polynomial.C (y i) * Polynomial.X) =
              ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset, Polynomial.C (∏ j ∈ B, y j) * Polynomial.X ^ B.card := by
            have h1 : ∀ i : Fin r, (1 : ℂ[X]) + Polynomial.C (y i) * Polynomial.X =
                Polynomial.C (y i) * Polynomial.X + 1 := fun i => add_comm _ _
            simp_rw [h1]; rw [Finset.prod_add]; refine Finset.sum_congr rfl fun B _ => ?_
            rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, map_prod, Finset.prod_const]
          have hcoeff_eq := congrArg (fun P : ℂ[X] => P.coeff k) (hcol.symm.trans hrow)
          dsimp only at hcoeff_eq
          rw [hprod_exp, Finset.sum_mul, Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff] at hcoeff_eq
          have hfilt_eq : ∀ (f : Finset (Fin r) → ℂ),
              ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset, (Polynomial.C (f B) * Polynomial.X ^ B.card).coeff k =
              ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k, f B := fun f => by
            have h1 : ∀ B, (Polynomial.C (f B) * Polynomial.X ^ B.card).coeff k = if B.card = k then f B else 0 := fun B => by
              rw [Polynomial.coeff_C_mul_X_pow]; simp [eq_comm]
            simp_rw [h1, ← Finset.sum_filter]; congr 1; ext B; simp [Finset.mem_powersetCard]
          have hR : ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset,
              (Polynomial.C (∏ j ∈ B, y j) * Polynomial.X ^ B.card *
                Polynomial.C (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).det).coeff k =
              (∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k, ∏ j ∈ B, y j) *
                (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).det := by
            have h2 : ∀ B, Polynomial.C (∏ j ∈ B, y j) * Polynomial.X ^ B.card *
                Polynomial.C (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).det =
                Polynomial.C ((∏ j ∈ B, y j) * (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).det) *
                  Polynomial.X ^ B.card := fun B => by rw [map_mul]; ring
            simp_rw [h2, hfilt_eq, Finset.sum_mul]
          rw [hfilt_eq, hR] at hcoeff_eq; exact hcoeff_eq
        have hgroup : ∀ (f : Finset (Fin r) → ℂ),
            ∑ B ∈ (Finset.univ : Finset (Fin r)).powerset, f B =
            ∑ k ∈ Finset.range (r + 1), ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k, f B := fun f => by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (r + 1))
            (fun B _ => Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ B).trans (by simp))))]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ (fun _ _ => rfl)
          ext B; simp [Finset.mem_powersetCard]
        rw [hgroup, hgroup]
        have hdet_eval : MvPolynomial.eval y (altBasisPoly r S) =
            (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j)).det := by
          rw [altBasisPoly, RingHom.map_det]; congr 1; ext i j; simp
        rw [hdet_eval, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpull1 : ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k,
              (-1 : ℂ) ^ a.1 * ((-1 : ℂ) ^ B.card * ((r + 1 - B.card : ℕ) : ℂ) * (x a) ^ (r - B.card)) *
                (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)).det =
            (-1 : ℂ) ^ a.1 * ((-1 : ℂ) ^ k * ((r + 1 - k : ℕ) : ℂ) * (x a) ^ (r - k)) *
              ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k,
                (Matrix.of fun i j : Fin r => (y i) ^ (S.1.orderEmbOfFin S.2 j + if j ∈ B then 1 else 0)).det := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.mp hB).2]
        have hpull2 : ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k,
              (-1 : ℂ) ^ B.card * ((r + 1 - B.card : ℕ) : ℂ) * (x a) ^ (r - B.card) * (∏ j ∈ B, y j) =
            ((-1 : ℂ) ^ k * ((r + 1 - k : ℕ) : ℂ) * (x a) ^ (r - k)) *
              ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard k, ∏ j ∈ B, y j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.mp hB).2]
        dsimp only [y] at hpull1 hpull2 hpieri ⊢
        simp only [Function.comp_apply] at hpull1 hpull2 hpieri ⊢
        rw [hpull1, hpull2, hpieri k]; ring
      rw [hlhs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hprod_erase : ∏ j : Fin r, (Polynomial.X - Polynomial.C (x (a.succAbove j))) =
          ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (x b)) := by
        refine Finset.prod_bij (fun j _ => a.succAbove j)
          (fun j _ => Finset.mem_erase.mpr ⟨Fin.succAbove_ne a j, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.succAbove_right_injective h)
          (fun b hb => by obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hb); exact ⟨j, Finset.mem_univ j, rfl⟩)
          (fun _ _ => rfl)
      rw [hpoly_coeff (x a) (fun j => x (a.succAbove j)), hprod_erase]; ring
  -- Divide `hnum` by `V (r + 1) x = (-1)^a * (∏_{b ≠ a} (x a - x b)) * V r (x ∘ a.succAbove)`!
  rw [hnum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hV_split : V (r + 1) x = (-1 : ℂ) ^ a.1 * (∏ b ∈ Finset.univ.erase a, (x a - x b)) * V r (x ∘ a.succAbove) := by
    have hsub := subsetVandermonde_insert x (Finset.univ.erase a) (Finset.notMem_erase a Finset.univ)
    rw [Finset.insert_erase (Finset.mem_univ a)] at hsub
    have hV1 : V (r + 1) x = subsetVandermonde x Finset.univ := rfl
    have hV2 : V r (x ∘ a.succAbove) = subsetVandermonde x (Finset.univ.erase a) := by
      simp only [V, subsetVandermonde]
      refine Finset.prod_bij (fun i _ => a.succAbove i)
        (fun i _ => Finset.mem_erase.mpr ⟨Fin.succAbove_ne a i, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Fin.succAbove_right_injective h)
        (fun b hb => by obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hb); exact ⟨i, Finset.mem_univ i, rfl⟩)
        (fun i _ => by
          refine Finset.prod_bij (fun j _ => a.succAbove j)
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Fin.succAbove_ne a j, Finset.mem_univ _⟩,
              Fin.strictMono_succAbove a (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => Fin.succAbove_right_injective h)
            (fun c hc => by
              have ⟨hce, hlt⟩ := Finset.mem_filter.mp hc
              obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hce)
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Fin.strictMono_succAbove a).lt_iff_lt.mp hlt⟩, rfl⟩)
            (fun _ _ => rfl))
    have hcard_lt : ((Finset.univ.erase a).filter fun c => c < a).card = a.1 := by
      have hf : (Finset.univ.erase a).filter (fun c => c < a) = Finset.univ.filter (fun c : Fin (r + 1) => c < a) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨ne_of_lt h, h⟩⟩
      rw [hf]
      have hfin : Finset.univ.filter (fun c : Fin (r + 1) => c < a) =
          (Finset.range a.1).attach.image fun t => ⟨t.1, lt_trans (Finset.mem_range.mp t.2) a.2⟩ := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h => ⟨c.1, h, Fin.ext rfl⟩, fun ⟨t, ht, he⟩ => he ▸ ht⟩
      rw [hfin, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    rw [hV1, hsub, hcard_lt, omegaPoly_eval, hV2]
  have hlog : (Polynomial.derivative (∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (x b)))).eval (x a) =
      (∏ b ∈ Finset.univ.erase a, (x a - x b)) * ∑ b ∈ Finset.univ.erase a, (x a - x b)⁻¹ := by
    have hgen : ∀ S : Finset (Fin (r + 1)), a ∉ S →
        (Polynomial.derivative (∏ b ∈ S, (Polynomial.X - Polynomial.C (x b)))).eval (x a) =
          (∏ b ∈ S, (x a - x b)) * ∑ b ∈ S, (x a - x b)⁻¹ := by
      intro S
      induction S using Finset.cons_induction with
      | empty => intro _; simp
      | cons u S hu ih =>
        intro haS
        have hau : x a - x u ≠ 0 := sub_ne_zero.mpr (hx.ne fun h => haS (h ▸ Finset.mem_cons_self u S))
        rw [Finset.prod_cons, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          ih (fun h => haS (Finset.mem_cons_of_mem h)), Finset.prod_cons, Finset.sum_cons, Polynomial.eval_prod]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        field_simp [hau]
    exact hgen (Finset.univ.erase a) (Finset.notMem_erase a Finset.univ)
  have hsum_e1 : ∑ i : Fin (r + 1), x i = x a + ∑ j : Fin r, x (a.succAbove j) := by
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ a)]
    congr 1
    refine Finset.sum_bij (fun b hb => Classical.choose (Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hb))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro b₁ hb₁ b₂ hb₂ hEq
      dsimp only at hEq
      have h1 := Classical.choose_spec (Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hb₁))
      have h2 := Classical.choose_spec (Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hb₂))
      rw [← h1, ← h2, hEq]
    · intro j _
      refine ⟨a.succAbove j, Finset.mem_erase.mpr ⟨Fin.succAbove_ne a j, Finset.mem_univ _⟩,
        Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne a j)))⟩
    · intro b hb; exact (congrArg x (Classical.choose_spec (Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hb)))).symm
  have hne1 : ∏ b ∈ Finset.univ.erase a, (x a - x b) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hb).symm)
  have hne2 : V r (x ∘ a.succAbove) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr (hx.ne (Fin.succAbove_right_injective.ne (ne_of_lt (Finset.mem_filter.mp hj).2)))
  have hne3 : (-1 : ℂ) ^ a.1 ≠ 0 := pow_ne_zero a.1 (by norm_num)
  have hev_prod : (∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (x b))).eval (x a) =
      ∏ b ∈ Finset.univ.erase a, (x a - x b) := by simp [Polynomial.eval_prod]
  rw [hV_split, hlog, hev_prod, hsum_e1]
  simp only [f_val]
  field_simp [hne1, hne2, hne3]; ring

/-! ## Section 3: `q = 2p` Structure, `2 × 2` Block Decomposition, and Wedge-Adjoint (Theorem 3.13(3)) -/

/-- **Theorem 3.13(3a-i) (Exact `q`-Euler identity at `q = 2p`).** -/
theorem theorem_3_13_part3a_qEuler {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    (Module.finrank ℂ (LinearMap.ker (TtildeModDeg (2 * p) p d hp)) : ℤ) -
      (Module.finrank ℂ ((extModShiftSubmodule (2 * p) (p + 1) d) ⧸
        LinearMap.range (TtildeModDeg (2 * p) p d hp)) : ℤ) =
    (qCatalan p).coeff d := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (TtildeModDeg (2 * p) p d hp)
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range (TtildeModDeg (2 * p) p d hp))
  have hdom := finrank_extModDegSubmodule (2 * p) p d
  have hcod := finrank_extModShiftSubmodule (2 * p) (p + 1) d
  have hcoeff_dom : (qBinom (2 * p) p).coeff d = (Module.finrank ℂ (extModDegSubmodule (2 * p) p d) : ℤ) := by
    rw [hdom, qBinom_coeff]
  have hcoeff_cod : (Polynomial.X * qBinom (2 * p) (p + 1)).coeff d =
      (Module.finrank ℂ (extModShiftSubmodule (2 * p) (p + 1) d) : ℤ) := by
    rw [hcod]
    cases d with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero]
      have hemp : (Finset.univ : Finset (SubFin (2 * p) (p + 1))).filter (fun K => degSubFin K + 1 = 0) = ∅ := by
        ext K; simp
      rw [hemp, Finset.card_empty, Nat.cast_zero]
    | succ d' =>
      rw [Polynomial.coeff_X_mul, qBinom_coeff]; congr 2; ext K; simp
  rw [qCatalan, Polynomial.coeff_sub, hcoeff_dom, hcoeff_cod]
  omega

private def minMissingPrefixCS (q m : ℕ) (hm : m < q) : Finset (Fin q) :=
  (Finset.range m).attach.image fun t => ⟨t.1, lt_trans (Finset.mem_range.mp t.2) hm⟩

private lemma card_minMissingPrefixCS (q m : ℕ) (hm : m < q) :
    (minMissingPrefixCS q m hm).card = m := by
  unfold minMissingPrefixCS
  rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

private lemma mem_minMissingPrefixCS {q m : ℕ} (hm : m < q) (x : Fin q) :
    x ∈ minMissingPrefixCS q m hm ↔ x.1 < m := by
  simp only [minMissingPrefixCS, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Finset.mem_range]
  exact ⟨fun ⟨t, ht, h⟩ => h ▸ ht, fun h => ⟨x.1, h, Fin.ext rfl⟩⟩

private def minMissingShiftCS (q m : ℕ) : Fin (q - m - 1) ↪ Fin q :=
  ⟨fun x => ⟨x.1 + m + 1, by have := x.2; omega⟩,
   fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩

private def minMissingEquivCS (q m j j_tot : ℕ) (hm : m < q) (hcard_eq : j + m = j_tot) :
    SubFin (q - m - 1) j ≃ {S : SubFin q j_tot // minMissing S.1 = m} where
  toFun T :=
    have hdisj : Disjoint (minMissingPrefixCS q m hm) (T.1.map (minMissingShiftCS q m)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        have hlt := (mem_minMissingPrefixCS hm x).mp h1
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp h2
        simp only [minMissingShiftCS, Function.Embedding.coeFn_mk] at hlt; omega
    have hcard : (minMissingPrefixCS q m hm ∪ T.1.map (minMissingShiftCS q m)).card = j_tot := by
      rw [Finset.card_union_of_disjoint hdisj, card_minMissingPrefixCS, Finset.card_map, T.2]; omega
    have hmm : minMissing (minMissingPrefixCS q m hm ∪ T.1.map (minMissingShiftCS q m)) = m := by
      have hm_not : (⟨m, hm⟩ : Fin q) ∉ minMissingPrefixCS q m hm ∪ T.1.map (minMissingShiftCS q m) := by
        simp only [Finset.mem_union, mem_minMissingPrefixCS, Finset.mem_map, not_or]
        refine ⟨by omega, fun ⟨y, _, h⟩ => by
          have := congrArg Fin.val h; simp only [minMissingShiftCS, Function.Embedding.coeFn_mk] at this; omega⟩
      have hle := minMissing_le_of_notMem (minMissingPrefixCS q m hm ∪ T.1.map (minMissingShiftCS q m)) hm_not
      have hne : (minMissingPrefixCS q m hm ∪ T.1.map (minMissingShiftCS q m))ᶜ.Nonempty :=
        ⟨⟨m, hm⟩, Finset.mem_compl.mpr hm_not⟩
      have hge : m ≤ minMissing (minMissingPrefixCS q m hm ∪ T.1.map (minMissingShiftCS q m)) := by
        by_contra hlt; push_neg at hlt
        have hmem := minMissing_mem_compl (minMissingPrefixCS q m hm ∪ T.1.map (minMissingShiftCS q m)) hne
        exact Finset.mem_compl.mp hmem (Finset.mem_union_left _ ((mem_minMissingPrefixCS hm _).mpr hlt))
      dsimp only at hle; omega
    ⟨⟨minMissingPrefixCS q m hm ∪ T.1.map (minMissingShiftCS q m), hcard⟩, hmm⟩
  invFun := fun ⟨S, hS⟩ =>
    let T0 : Finset (Fin (q - m - 1)) := (S.1.filter fun x => m < x.1).attach.image fun x =>
      ⟨x.1.1 - m - 1, by have := x.1.2; have := (Finset.mem_filter.mp x.2).2; omega⟩
    have hsplit : minMissingPrefixCS q m hm ∪ T0.map (minMissingShiftCS q m) = S.1 := by
      ext x
      simp only [Finset.mem_union, mem_minMissingPrefixCS, T0, Finset.mem_map, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, true_and, Finset.mem_filter, minMissingShiftCS, Function.Embedding.coeFn_mk]
      constructor
      · rintro (hlt | ⟨y, ⟨z, ⟨hzS, hzm⟩, rfl⟩, rfl⟩)
        · exact mem_of_lt_minMissing S.1 (by rw [hS]; exact hlt)
        · convert hzS using 1; apply Fin.ext; dsimp only; omega
      · intro hxS
        by_cases hlt : x.1 < m
        · exact Or.inl hlt
        · have hne : x.1 ≠ m := by
            intro heq
            have hneS : S.1ᶜ.Nonempty := (minMissing_lt_iff S.1).mp (by rw [hS]; exact hm)
            have hnot := Finset.mem_compl.mp (minMissing_mem_compl S.1 hneS)
            exact hnot (by convert hxS using 1; apply Fin.ext; exact hS.trans heq.symm)
          exact Or.inr ⟨⟨x.1 - m - 1, by have := x.2; omega⟩, ⟨x, ⟨hxS, by omega⟩, rfl⟩, Fin.ext (by dsimp only; omega)⟩
    have hdisj : Disjoint (minMissingPrefixCS q m hm) (T0.map (minMissingShiftCS q m)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        have hlt := (mem_minMissingPrefixCS hm x).mp h1
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp h2
        simp only [minMissingShiftCS, Function.Embedding.coeFn_mk] at hlt; omega
    have hcard : T0.card = j := by
      have := congrArg Finset.card hsplit
      rw [Finset.card_union_of_disjoint hdisj, card_minMissingPrefixCS, Finset.card_map, S.2] at this; omega
    ⟨T0, hcard⟩
  left_inv T := Subtype.ext (by
    ext y
    simp only [Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Finset.mem_filter,
      Finset.mem_union, mem_minMissingPrefixCS, Finset.mem_map]
    constructor
    · rintro ⟨x, ⟨hlt | ⟨z, hzT, rfl⟩, hxm⟩, hy⟩
      · omega
      · convert hzT using 1; apply Fin.ext
        have := congrArg Fin.val hy; simp only [minMissingShiftCS, Function.Embedding.coeFn_mk] at this ⊢; omega
    · intro hyT
      refine ⟨minMissingShiftCS q m y, ⟨Or.inr ⟨y, hyT, rfl⟩, by simp only [minMissingShiftCS, Function.Embedding.coeFn_mk]; omega⟩,
        Fin.ext (by simp only [minMissingShiftCS, Function.Embedding.coeFn_mk]; omega)⟩)
  right_inv := fun ⟨S, hS⟩ => Subtype.ext (Subtype.ext (by
    ext x
    simp only [Finset.mem_union, mem_minMissingPrefixCS, Finset.mem_map, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, true_and, Finset.mem_filter, minMissingShiftCS, Function.Embedding.coeFn_mk]
    constructor
    · rintro (hlt | ⟨y, ⟨z, ⟨hzS, hzm⟩, rfl⟩, rfl⟩)
      · exact mem_of_lt_minMissing S.1 (by rw [hS]; exact hlt)
      · convert hzS using 1; apply Fin.ext; dsimp only; omega
    · intro hxS
      by_cases hlt : x.1 < m
      · exact Or.inl hlt
      · have hne : x.1 ≠ m := by
          intro heq
          have hneS : S.1ᶜ.Nonempty := (minMissing_lt_iff S.1).mp (by rw [hS]; exact hm)
          have hnot := Finset.mem_compl.mp (minMissing_mem_compl S.1 hneS)
          exact hnot (by convert hxS using 1; apply Fin.ext; exact hS.trans heq.symm)
        exact Or.inr ⟨⟨x.1 - m - 1, by have := x.2; omega⟩, ⟨x, ⟨hxS, by omega⟩, rfl⟩, Fin.ext (by dsimp only; omega)⟩))

private lemma minMissingEquivCS_val (q m j j_tot : ℕ) (hm : m < q) (hcard_eq : j + m = j_tot)
    (T : SubFin (q - m - 1) j) :
    (minMissingEquivCS q m j j_tot hm hcard_eq T).1.1 =
      minMissingPrefixCS q m hm ∪ T.1.map (minMissingShiftCS q m) := rfl

private lemma minMissingPrefixCS_union_sub_iff {q m : ℕ} (hm : m < q)
    (I J : Finset (Fin (q - m - 1))) :
    minMissingPrefixCS q m hm ∪ I.map (minMissingShiftCS q m) ⊆
      minMissingPrefixCS q m hm ∪ J.map (minMissingShiftCS q m) ↔ I ⊆ J := by
  constructor
  · intro h x hx
    rcases Finset.mem_union.mp (h (Finset.mem_union_right _ (Finset.mem_map_of_mem _ hx))) with hp1 | hp2
    · have hlt := (mem_minMissingPrefixCS hm _).mp hp1
      simp only [minMissingShiftCS, Function.Embedding.coeFn_mk] at hlt; omega
    · obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp hp2
      exact (minMissingShiftCS q m).injective heq ▸ hy
  · intro h
    exact Finset.union_subset_union_right (Finset.map_subset_map.mpr h)

private lemma minMissingPrefixCS_union_sdiff {q m : ℕ} (hm : m < q)
    (I J : Finset (Fin (q - m - 1))) :
    (minMissingPrefixCS q m hm ∪ J.map (minMissingShiftCS q m)) \
      (minMissingPrefixCS q m hm ∪ I.map (minMissingShiftCS q m)) =
    (J \ I).map (minMissingShiftCS q m) := by
  ext u; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, not_or]
  constructor
  · rintro ⟨h1 | ⟨x, hxJ, rfl⟩, hn1, hn2⟩
    · exact absurd h1 hn1
    · exact ⟨x, ⟨hxJ, fun hxI => hn2 ⟨x, hxI, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hxJ, hxI⟩, rfl⟩
    refine ⟨Or.inr ⟨x, hxJ, rfl⟩, fun hp1 => ?_,
      fun ⟨y, hyI, heq⟩ => hxI ((minMissingShiftCS q m).injective heq ▸ hyI)⟩
    have hlt := (mem_minMissingPrefixCS hm _).mp hp1
    simp only [minMissingShiftCS, Function.Embedding.coeFn_mk] at hlt; omega

private lemma missingBelow_minMissingPrefixCS_union {q m : ℕ} (hm : m < q)
    (J : Finset (Fin (q - m - 1))) (a : Fin (q - m - 1)) :
    missingBelow (minMissingPrefixCS q m hm ∪ J.map (minMissingShiftCS q m))
      (minMissingShiftCS q m a) = 1 + missingBelow J a := by
  simp only [missingBelow]
  have hsplit : Finset.univ.filter (fun c : Fin q =>
        c ∉ minMissingPrefixCS q m hm ∪ J.map (minMissingShiftCS q m) ∧
          c < minMissingShiftCS q m a) =
      insert ⟨m, hm⟩ ((Finset.univ.filter fun c : Fin (q - m - 1) => c ∉ J ∧ c < a).map
        (minMissingShiftCS q m)) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_or,
      Finset.mem_insert, Finset.mem_map, mem_minMissingPrefixCS]
    constructor
    · rintro ⟨⟨hnp, hnj⟩, hlt⟩
      by_cases hcm : c.1 = m
      · exact Or.inl (Fin.ext hcm)
      · refine Or.inr ⟨⟨c.1 - m - 1, by have := c.2; omega⟩, ⟨?_, ?_⟩,
          Fin.ext (by simp only [minMissingShiftCS, Function.Embedding.coeFn_mk]; omega)⟩
        · intro hmem
          exact hnj ⟨_, hmem, Fin.ext (by simp only [minMissingShiftCS, Function.Embedding.coeFn_mk]; omega)⟩
        · simp only [Fin.lt_def, minMissingShiftCS, Function.Embedding.coeFn_mk] at hlt ⊢; omega
    · rintro (rfl | ⟨y, ⟨hyJ, hya⟩, rfl⟩)
      · refine ⟨⟨by dsimp only; omega, fun ⟨y, _, heq⟩ => ?_⟩,
          by simp only [Fin.lt_def, minMissingShiftCS, Function.Embedding.coeFn_mk]; omega⟩
        have := congrArg Fin.val heq
        simp only [minMissingShiftCS, Function.Embedding.coeFn_mk] at this; omega
      · refine ⟨⟨by simp only [minMissingShiftCS, Function.Embedding.coeFn_mk]; omega,
          fun ⟨z, hzJ, heq⟩ => hyJ ((minMissingShiftCS q m).injective heq ▸ hzJ)⟩,
          by simp only [Fin.lt_def, minMissingShiftCS, Function.Embedding.coeFn_mk] at hya ⊢; omega⟩
  rw [hsplit, Finset.card_insert_of_notMem, Finset.card_map]; omega
  rintro hmem; obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hmem
  have := congrArg Fin.val hy
  simp only [minMissingShiftCS, Function.Embedding.coeFn_mk] at this; omega

private lemma tropicalLimitMat_2p_entry {p m : ℕ} (hp : 1 ≤ p) (hm : m ≤ p - 1)
    (J' : SubFin (2 * p - m - 1) (p - 1 - m + 1)) (I' : SubFin (2 * p - m - 1) (p - 1 - m))
    (J0 : SubFin (2 * p) (p - 1 + 1)) (I0 : SubFin (2 * p) (p - 1))
    (hJ_val : J0.1 = minMissingPrefixCS (2 * p) m (by omega) ∪ J'.1.map (minMissingShiftCS (2 * p) m))
    (hI_val : I0.1 = minMissingPrefixCS (2 * p) m (by omega) ∪ I'.1.map (minMissingShiftCS (2 * p) m))
    (hJ_mm : minMissing J0.1 = m) (hI_mm : minMissing I0.1 = m) :
    tropicalBs false (2 * p - m - 1) (p - 1 - m) (1 : ℂ) J' I' =
      tropicalLimitMat false (2 * p) (p - 1) J0 I0 := by
  simp only [tropicalBs, tropicalLimitMat, Bool.false_eq_true, ↓reduceIte, one_mul]
  have hsub_iff : I0.1 ⊆ J0.1 ↔ I'.1 ⊆ J'.1 := by
    rw [hI_val, hJ_val]; exact minMissingPrefixCS_union_sub_iff (by omega) I'.1 J'.1
  by_cases hsub : I'.1 ⊆ J'.1
  · rw [dif_pos hsub, if_pos ⟨hsub_iff.mpr hsub, hI_mm.trans hJ_mm.symm⟩]
    have hsdiff : J0.1 \ I0.1 = (J'.1 \ I'.1).map (minMissingShiftCS (2 * p) m) := by
      rw [hJ_val, hI_val]; exact minMissingPrefixCS_union_sdiff (by omega) I'.1 J'.1
    rw [hsdiff, Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hmiss : missingBelow J0.1 (minMissingShiftCS (2 * p) m a) = 1 + missingBelow J'.1 a := by
      rw [hJ_val]; exact missingBelow_minMissingPrefixCS_union (by omega) J'.1 a
    rw [hmiss]; push_cast; ring
  · rw [dif_neg hsub, if_neg (fun h => hsub (hsub_iff.mp h.1))]

private lemma tropicalLimitMat_2p_inj {p : ℕ} (hp : 1 ≤ p) :
    Function.Injective (tropicalLimitMat false (2 * p) (p - 1)).mulVecLin := by
  classical
  let L0 := tropicalLimitMat false (2 * p) (p - 1)
  rw [injective_iff_map_eq_zero]
  intro v hv
  ext I
  let m : ℕ := minMissing I.1
  have hm_le : m ≤ p - 1 := by have := minMissing_le_card I.1; rw [I.2] at this; exact this
  have hm_lt : m < 2 * p := by omega
  let N' := 2 * p - m - 1
  let k' := p - 1 - m
  have hk'N' : k' < N' := by omega
  let eR : SubFin N' (k' + 1) ≃ {J : SubFin (2 * p) (p - 1 + 1) // minMissing J.1 = m} :=
    minMissingEquivCS (2 * p) m (k' + 1) (p - 1 + 1) hm_lt (by omega)
  let eC : SubFin N' k' ≃ {I' : SubFin (2 * p) (p - 1) // minMissing I'.1 = m} :=
    minMissingEquivCS (2 * p) m k' (p - 1) hm_lt (by omega)
  let v_m : SubFin N' k' → ℂ := fun I' => v (eC I').1
  have hfull := tropicalBs_full_rank_C false N' k' hk'N' (1 : ℂ) (by
    simp only [Bool.false_eq_true, ↓reduceIte]; constructor
    · intro t _ h0; have := congrArg Complex.re h0; simp at this; linarith
    · intro t _ h0; have := congrArg Complex.re h0; simp at this; linarith)
  have hch_le : Nat.choose N' k' ≤ Nat.choose N' (k' + 1) := by
    have h1 := Nat.choose_succ_right_eq N' k'
    have : k' + 1 ≤ N' - k' := by omega
    nlinarith
  rw [min_eq_right hch_le] at hfull
  have hcard_sf : Fintype.card (SubFin N' k') = Nat.choose N' k' := by
    have heq : SubFin N' k' ≃ Finset.powersetCard k' (univ : Finset (Fin N')) :=
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hB_inj : Function.Injective (tropicalBs false N' k' (1 : ℂ)).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker (tropicalBs false N' k' (1 : ℂ)).mulVecLin
    change (tropicalBs false N' k' (1 : ℂ)).rank + _ = _ at hrn
    rw [hfull, Module.finrank_pi, hcard_sf] at hrn; omega
  have hmv0 : (tropicalBs false N' k' (1 : ℂ)).mulVec v_m = 0 := by
    ext J'
    have hrow := congrFun hv (eR J').1
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow ⊢
    rw [← hrow]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun I' : SubFin (2 * p) (p - 1) => minMissing I'.1 = m))]
    · refine Finset.sum_bij (fun (I' : SubFin N' k') _ => (eC I').1)
        (fun I' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eC I').2⟩)
        (fun _ _ _ _ h => eC.injective (Subtype.ext h))
        (fun I' hI' => ⟨eC.symm ⟨I', (Finset.mem_filter.mp hI').2⟩, Finset.mem_univ _, congrArg Subtype.val (eC.apply_symm_apply _)⟩)
        (fun I' _ => ?_)
      have hent : tropicalBs false N' k' (1 : ℂ) J' I' = L0 (eR J').1 (eC I').1 :=
        tropicalLimitMat_2p_entry hp hm_le J' I' (eR J').1 (eC I').1
          (minMissingEquivCS_val (2 * p) m (k' + 1) (p - 1 + 1) hm_lt (by omega) J')
          (minMissingEquivCS_val (2 * p) m k' (p - 1) hm_lt (by omega) I')
          (eR J').2 (eC I').2
      rw [hent]
    · intro I' _ hnot
      have hne : minMissing I'.1 ≠ minMissing (eR J').1.1 := by
        rw [(eR J').2]; intro heq; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      simp [tropicalLimitMat, hne]
  have hv_m0 : v_m = 0 := hB_inj (by rw [Matrix.mulVecLin_apply, map_zero]; exact hmv0)
  have hIeq := congrFun hv_m0 (eC.symm ⟨I, rfl⟩)
  simpa [v_m] using hIeq

/-- **Theorem 3.13(3a-ii) (Zariski-generic surjectivity of `T_p^{signless}(α)` at `q = 2p` with kernel dim `C_p`).** -/
theorem theorem_3_13_part3a_generic_surj {p : ℕ} (hp : 1 ≤ p) :
    ∃ P : MvPolynomial (Fin (2 * p)) ℂ, P ≠ 0 ∧
      ∀ α : Fin (2 * p) → ℂ, Function.Injective α → MvPolynomial.eval α P ≠ 0 →
        Function.Surjective (complementOp (2 * p) p α).mulVecLin ∧
        Module.finrank ℂ (LinearMap.ker (complementOp (2 * p) p α).mulVecLin) = catalan p := by
  classical
  let L0 := tropicalLimitMat false (2 * p) (p - 1)
  have hL0_inj : Function.Injective L0.mulVecLin := tropicalLimitMat_2p_inj hp
  -- Extract a nonzero square minor of `L0` of size `k := choose (2p) (p - 1)` (= number of columns of `L0`!)
  let k := Fintype.card (SubFin (2 * p) (p - 1))
  have hL0_rk : L0.rank = k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L0.mulVecLin
    rw [LinearMap.ker_eq_bot.mpr hL0_inj, finrank_bot, add_zero, Module.finrank_pi] at hrn; exact hrn
  obtain ⟨rowS, colS_fn, hdet0_fn⟩ : ∃ (rS : Fin k → SubFin (2 * p) (p - 1 + 1))
      (cS : Fin k → SubFin (2 * p) (p - 1)), (L0.submatrix rS cS).det ≠ 0 := by
    have hrk_ge : k ≤ L0.rank := hL0_rk.ge
    -- Find `k` linearly independent rows of `L0` (same rank `k` as `L0ᵀ`)!
    have hL0T_rk : L0ᵀ.rank = k := by rw [Matrix.rank_transpose]; exact hL0_rk
    obtain ⟨rS, hrS_li⟩ : ∃ rS : Fin k → SubFin (2 * p) (p - 1 + 1),
        LinearIndependent ℂ (fun i => L0 (rS i)) := by
      have hspanR : Submodule.span ℂ (Set.range (fun J : SubFin (2 * p) (p - 1 + 1) => L0 J)) = LinearMap.range L0ᵀ.mulVecLin := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨J, rfl⟩
          exact ⟨Pi.single J 1, by ext I; simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
        · rintro _ ⟨w, rfl⟩
          have hw : L0ᵀ.mulVecLin w = ∑ J, w J • L0 J := by ext I; simp [Matrix.vecMul, dotProduct]
          rw [hw]; exact Submodule.sum_mem _ fun J _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, rfl⟩)
      obtain ⟨sR, hsR_sub, hsR_span, hsR_li⟩ := exists_linearIndependent ℂ (Set.range (fun J : SubFin (2 * p) (p - 1 + 1) => L0 J))
      have hsR_fin : sR.Finite := (Set.finite_range _).subset hsR_sub
      haveI : Fintype sR := hsR_fin.fintype
      have hcard_sR : hsR_fin.toFinset.card = k := by
        have h1 : Module.finrank ℂ (Submodule.span ℂ sR) = k := by rw [hsR_span, hspanR]; exact hL0T_rk
        rw [finrank_span_set_eq_card hsR_li] at h1
        simpa [Set.Finite.card_toFinset] using h1
      have hpickR : ∀ v : hsR_fin.toFinset, ∃ J : SubFin (2 * p) (p - 1 + 1), L0 J = v.1 := fun v => hsR_sub (hsR_fin.mem_toFinset.mp v.2)
      let eR0 : Fin k ≃ hsR_fin.toFinset := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_sR])).symm
      refine ⟨fun i => (hpickR (eR0 i)).choose, ?_⟩
      have hcomp : (fun i => L0 ((hpickR (eR0 i)).choose)) =
          (Subtype.val : sR → _) ∘ (fun i => ⟨(eR0 i).1, hsR_fin.mem_toFinset.mp (eR0 i).2⟩) := by
        funext i; exact (hpickR (eR0 i)).choose_spec
      rw [hcomp]
      exact hsR_li.comp _ fun i j (h : (⟨(eR0 i).1, _⟩ : sR) = ⟨(eR0 j).1, _⟩) =>
        eR0.injective (Subtype.ext (by simpa using congrArg Subtype.val h))
    let cE : Fin k ≃ SubFin (2 * p) (p - 1) := (Fintype.equivFin (SubFin (2 * p) (p - 1))).symm
    refine ⟨rS, cE, ?_⟩
    by_contra h0
    rw [← Matrix.det_transpose] at h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv_ne; ext i
    exact Fintype.linearIndependent_iff.mp hrS_li v (funext fun I => by
      have hI := congrFun hv0 (cE.symm I)
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hI) i
  let colS : Fin k ≃ SubFin (2 * p) (p - 1) :=
    Equiv.ofBijective colS_fn ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => by
      by_contra hne
      have h0 : (L0.submatrix rowS colS_fn).det = 0 :=
        Matrix.det_zero_of_column_eq hne fun i => by simp [Matrix.submatrix_apply, hab]
      exact hdet0_fn h0, by simp [k]⟩)
  have hdet0 : (L0.submatrix rowS colS).det ≠ 0 := hdet0_fn
  -- Tropical curve `α_t(a) = t⁻¹^a` proves `P := det((logDerivPolyMat false (2p) (p-1)).submatrix rowS colS) ≠ 0`!
  let M_t : ℝ → Matrix (SubFin (2 * p) (p - 1 + 1)) (SubFin (2 * p) (p - 1)) ℂ := fun t J I =>
    if I.1 ⊆ J.1 then
      ∑ a ∈ J.1 \ I.1, ∑ b ∈ J.1ᶜ,
        if b < a then (1 - ((t : ℂ) ^ (a.1 - b.1)))⁻¹
        else -(((t : ℂ) ^ (b.1 - a.1)) * (1 - ((t : ℂ) ^ (b.1 - a.1)))⁻¹)
    else 0
  have hM_tendsto : Filter.Tendsto (fun t : ℝ => ((M_t t).submatrix rowS colS).det)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((L0.submatrix rowS colS).det)) := by
    have hentry : ∀ i j : Fin k,
        Filter.Tendsto (fun t : ℝ => M_t t (rowS i) (colS j))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (L0 (rowS i) (colS j))) := by
      intro i j; set J := rowS i; set I := colS j
      by_cases hsub : I.1 ⊆ J.1
      · obtain ⟨a, haJ, haI, hsdiff, _⟩ := sdiff_singleton_of_subset hsub
        have hterm : ∀ b ∈ J.1ᶜ, Filter.Tendsto (fun t : ℝ =>
              if b < a then (1 - ((t : ℂ) ^ (a.1 - b.1)))⁻¹
              else -(((t : ℂ) ^ (b.1 - a.1)) * (1 - ((t : ℂ) ^ (b.1 - a.1)))⁻¹))
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (if b < a then (1 : ℂ) else 0)) := fun b hb => by
          have hab : a ≠ b := fun heq => Finset.mem_compl.mp hb (heq ▸ haJ)
          have ht0 : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
            (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
          by_cases hba : b < a
          · simp only [hba, ↓reduceIte]
            have hpow : Filter.Tendsto (fun t : ℝ => (t : ℂ) ^ (a.1 - b.1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
              simpa [zero_pow (show a.1 - b.1 ≠ 0 by omega)] using ht0.pow (a.1 - b.1)
            simpa using (tendsto_const_nhds.sub hpow).inv₀ (by norm_num : (1 : ℂ) - 0 ≠ 0)
          · simp only [hba, ↓reduceIte]
            have hlt : a < b := lt_of_le_of_ne (not_lt.mp hba) hab
            have hpow : Filter.Tendsto (fun t : ℝ => (t : ℂ) ^ (b.1 - a.1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
              simpa [zero_pow (show b.1 - a.1 ≠ 0 by omega)] using ht0.pow (b.1 - a.1)
            simpa using (hpow.mul ((tendsto_const_nhds.sub hpow).inv₀ (by norm_num : (1 : ℂ) - 0 ≠ 0))).neg
        have hsum_val : (∑ b ∈ J.1ᶜ, if b < a then (1 : ℂ) else 0) = (missingBelow J.1 a : ℂ) := by
          rw [Finset.sum_boole, missingBelow]; congr 2; ext b; simp [Finset.mem_filter, Finset.mem_compl]
        have hlim_eq : (missingBelow J.1 a : ℂ) = L0 J I := by
          simp only [L0, tropicalLimitMat, hsub, true_and, hsdiff, Finset.sum_singleton, Bool.false_eq_true, ↓reduceIte, one_mul]
          by_cases hm : minMissing I.1 = minMissing J.1
          · rw [if_pos hm]
          · rw [if_neg hm]
            have hmiss0 : missingBelow J.1 a = 0 := by
              rw [missingBelow, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro c hc; have ⟨_, hcJ, hca⟩ := Finset.mem_filter.mp hc
              have hleJ := minMissing_le_of_notMem J.1 hcJ
              have hmin_eq : minMissing I.1 = minMissing J.1 := by
                have hneJ : J.1ᶜ.Nonempty := ⟨c, Finset.mem_compl.mpr hcJ⟩
                have hneI : I.1ᶜ.Nonempty := ⟨c, Finset.mem_compl.mpr fun h => hcJ (hsub h)⟩
                have hle1 : minMissing I.1 ≤ minMissing J.1 :=
                  minMissing_le_of_notMem I.1 fun h => Finset.mem_compl.mp (minMissing_mem_compl J.1 hneJ) (hsub h)
                have hle2 : minMissing J.1 ≤ minMissing I.1 := by
                  have hmI := minMissing_mem_compl I.1 hneI
                  by_cases hJmem : (⟨minMissing I.1, (minMissing_lt_iff I.1).mpr hneI⟩ : Fin (2 * p)) ∈ J.1
                  · have heq_a : (⟨minMissing I.1, (minMissing_lt_iff I.1).mpr hneI⟩ : Fin (2 * p)) = a := by
                      have : (⟨minMissing I.1, (minMissing_lt_iff I.1).mpr hneI⟩ : Fin (2 * p)) ∈ J.1 \ I.1 :=
                        Finset.mem_sdiff.mpr ⟨hJmem, Finset.mem_compl.mp hmI⟩
                      rw [hsdiff, Finset.mem_singleton] at this; exact this
                    have : minMissing I.1 = a.1 := congrArg Fin.val heq_a; omega
                  · exact minMissing_le_of_notMem J.1 hJmem
                omega
              exact hm hmin_eq
            rw [hmiss0, Nat.cast_zero]
        have hMt_eq : (fun t : ℝ => M_t t J I) = fun t : ℝ =>
            ∑ b ∈ J.1ᶜ, if b < a then (1 - ((t : ℂ) ^ (a.1 - b.1)))⁻¹
              else -(((t : ℂ) ^ (b.1 - a.1)) * (1 - ((t : ℂ) ^ (b.1 - a.1)))⁻¹) := funext fun t => by simp [M_t, hsub, hsdiff]
        rw [hMt_eq, ← hlim_eq, ← hsum_val]; exact tendsto_finset_sum J.1ᶜ hterm
      · have h1 : (fun t : ℝ => M_t t J I) = fun _ => 0 := funext fun t => by simp [M_t, hsub]
        have h2 : L0 J I = 0 := by simp [L0, tropicalLimitMat, hsub]
        rw [h1, h2]; exact tendsto_const_nhds
    simp_rw [Matrix.det_apply]
    refine tendsto_finset_sum Finset.univ fun σ _ => (tendsto_finset_prod Finset.univ fun i _ => hentry (σ i) i).const_smul (Equiv.Perm.sign σ)
  have hev1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ((M_t t).submatrix rowS colS).det ≠ 0 :=
    hM_tendsto.eventually_ne hdet0
  have hev2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hev3 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t₀, ht₀_nz, ht₀_lt, ht₀_pos⟩ := (hev1.and (hev2.and hev3)).exists
  let α₀ : Fin (2 * p) → ℂ := fun a => ((t₀ : ℂ)⁻¹) ^ a.1
  have hα₀_inj : Function.Injective α₀ := fun a b hab => by
    have hgt1 : (1 : ℝ) < t₀⁻¹ := one_lt_inv₀ ht₀_pos |>.mpr ht₀_lt
    have hreal : (t₀⁻¹ : ℝ) ^ a.1 = (t₀⁻¹ : ℝ) ^ b.1 := by exact_mod_cast (by simpa [α₀] using hab : ((t₀⁻¹ ^ a.1 : ℝ) : ℂ) = ((t₀⁻¹ ^ b.1 : ℝ) : ℂ))
    exact Fin.ext (StrictMono.injective (pow_right_strictMono₀ hgt1) hreal)
  have hMt_scaled : ∀ (J : SubFin (2 * p) (p - 1 + 1)) (I : SubFin (2 * p) (p - 1)),
      M_t t₀ J I = ((t₀ : ℂ) ^ (∑ x ∈ I.1, x.1)) * ((t₀ : ℂ)⁻¹ ^ (∑ x ∈ J.1, x.1)) * logDerivMat false (2 * p) (p - 1) α₀ J I := by
    intro J I; simp only [M_t, logDerivMat, Bool.false_eq_true, ↓reduceIte, one_mul]
    by_cases hsub : I.1 ⊆ J.1
    · rw [if_pos hsub, if_pos hsub]
      obtain ⟨a, haJ, haI, hsdiff, hJins⟩ := sdiff_singleton_of_subset hsub
      rw [hsdiff, Finset.sum_singleton, Finset.sum_singleton]
      have hsumJ : ∑ x ∈ J.1, x.1 = a.1 + ∑ x ∈ I.1, x.1 := by rw [hJins, Finset.sum_insert haI]
      have ht₀c : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀_pos.ne'
      have hscale : (t₀ : ℂ) ^ (∑ x ∈ I.1, x.1) * (t₀ : ℂ)⁻¹ ^ (∑ x ∈ J.1, x.1) = (t₀ : ℂ)⁻¹ ^ a.1 := by
        simp only [inv_pow]; rw [hsumJ, pow_add]; field_simp [pow_ne_zero _ ht₀c]
      rw [hscale, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hab : a ≠ b := fun heq => Finset.mem_compl.mp hb (heq ▸ haJ)
      have hne_sub : α₀ a - α₀ b ≠ 0 := sub_ne_zero.mpr (hα₀_inj.ne hab)
      have hlt_pow : ∀ d : ℕ, 0 < d → (1 : ℂ) - (t₀ : ℂ) ^ d ≠ 0 := fun d hd h0 => by
        have hr : t₀ ^ d = 1 := by exact_mod_cast (sub_eq_zero.mp h0).symm
        linarith [pow_lt_one₀ ht₀_pos.le ht₀_lt hd.ne']
      by_cases hba : b < a
      · rw [if_pos hba]
        have h1 : (1 - (t₀ : ℂ) ^ (a.1 - b.1)) * (t₀ : ℂ)⁻¹ ^ a.1 = α₀ a - α₀ b := by
          simp only [α₀, inv_pow]
          have hpa : (t₀ : ℂ) ^ a.1 = (t₀ : ℂ) ^ (a.1 - b.1) * (t₀ : ℂ) ^ b.1 := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hba)]
          rw [hpa]; field_simp [pow_ne_zero _ ht₀c]
        have hden := hlt_pow (a.1 - b.1) (by omega)
        rw [eq_comm, ← div_eq_mul_inv, div_eq_iff hne_sub, ← h1]; field_simp [hden]
      · rw [if_neg hba]; have hlt : a < b := lt_of_le_of_ne (not_lt.mp hba) hab
        have h1 : (t₀ : ℂ) ^ (b.1 - a.1) * (α₀ a - α₀ b) = -((1 - (t₀ : ℂ) ^ (b.1 - a.1)) * (t₀ : ℂ)⁻¹ ^ a.1) := by
          simp only [α₀, inv_pow]
          have hpb : (t₀ : ℂ) ^ b.1 = (t₀ : ℂ) ^ (b.1 - a.1) * (t₀ : ℂ) ^ a.1 := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
          rw [hpb]; field_simp [pow_ne_zero _ ht₀c]; ring
        have hden := hlt_pow (b.1 - a.1) (by omega)
        rw [eq_comm, ← div_eq_mul_inv, div_eq_iff hne_sub]; field_simp [hden]; linear_combination h1
    · rw [if_neg hsub, if_neg hsub, mul_zero]
  let P : MvPolynomial (Fin (2 * p)) ℂ := ((logDerivPolyMat false (2 * p) (p - 1)).submatrix rowS colS).det
  have hP_ne : P ≠ 0 := by
    intro h0
    have hdet_L0 : ((logDerivMat false (2 * p) (p - 1) α₀).submatrix rowS colS).det ≠ 0 := by
      have hfac : (M_t t₀).submatrix rowS colS =
          Matrix.diagonal (fun i : Fin k => (t₀ : ℂ)⁻¹ ^ (∑ x ∈ (rowS i).1, x.1)) *
          ((logDerivMat false (2 * p) (p - 1) α₀).submatrix rowS colS) *
          Matrix.diagonal (fun j : Fin k => (t₀ : ℂ) ^ (∑ x ∈ (colS j).1, x.1)) := by
        ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hMt_scaled]; ring
      rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at ht₀_nz
      exact right_ne_zero_of_mul (left_ne_zero_of_mul ht₀_nz)
    have hev0 := congrArg (MvPolynomial.eval α₀) h0
    rw [map_zero, RingHom.map_det] at hev0
    have hmap : (MvPolynomial.eval α₀).mapMatrix ((logDerivPolyMat false (2 * p) (p - 1)).submatrix rowS colS) =
        (MvPolynomial.eval α₀ (vandermondePoly (2 * p))) • ((logDerivMat false (2 * p) (p - 1) α₀).submatrix rowS colS) := by
      ext i j; simpa using congrFun (congrFun (logDerivPolyMat_eval false hα₀_inj) (rowS i)) (colS j)
    rw [hmap, Matrix.det_smul, Fintype.card_fin] at hev0
    exact mul_ne_zero (pow_ne_zero k (vandermondePoly_eval_ne_zero hα₀_inj)) hdet_L0 hev0
  refine ⟨P, hP_ne, fun α hα hP_eval => ?_⟩
  -- Nonzero `k × k` minor of `logDerivMat false (2p) (p-1) α` forces injectivity of `logDerivMat`, hence surjectivity of `complementOp`!
  have hdet_ne : ((logDerivMat false (2 * p) (p - 1) α).submatrix rowS colS).det ≠ 0 := by
    rw [RingHom.map_det] at hP_eval
    have hmap : (MvPolynomial.eval α).mapMatrix ((logDerivPolyMat false (2 * p) (p - 1)).submatrix rowS colS) =
        (MvPolynomial.eval α (vandermondePoly (2 * p))) • ((logDerivMat false (2 * p) (p - 1) α).submatrix rowS colS) := by
      ext i j; simpa using congrFun (congrFun (logDerivPolyMat_eval false hα) (rowS i)) (colS j)
    rw [hmap, Matrix.det_smul, Fintype.card_fin] at hP_eval
    exact right_ne_zero_of_mul hP_eval
  have hL_inj : Function.Injective (logDerivMat false (2 * p) (p - 1) α).mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hw : ((logDerivMat false (2 * p) (p - 1) α).submatrix rowS colS).mulVec (v ∘ colS) = 0 := by
      ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply, Pi.zero_apply]
      rw [Equiv.sum_comp colS (fun I => logDerivMat false (2 * p) (p - 1) α (rowS i) I * v I)]
      exact congrFun hv (rowS i)
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hw
    ext I; simpa using congrFun h0 (colS.symm I)
  -- Dualize via `complementOp_eq_transpose_logDeriv`: `complementOp (2p) p α` has rank `choose (2p) (p + 1)` (= full row rank)!
  let eR : SubFin (2 * p) (p + 1) ≃ SubFin (2 * p) (p - 1) :=
    { toFun := fun M => ⟨M.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, M.2]; omega⟩
      invFun := fun I => ⟨I.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega⟩
      left_inv := fun M => Subtype.ext (compl_compl M.1)
      right_inv := fun I => Subtype.ext (compl_compl I.1) }
  let eC : SubFin (2 * p) p ≃ SubFin (2 * p) (p - 1 + 1) :=
    { toFun := fun K => ⟨K.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, K.2]; omega⟩
      invFun := fun J => ⟨J.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, J.2]; omega⟩
      left_inv := fun K => Subtype.ext (compl_compl K.1)
      right_inv := fun J => Subtype.ext (compl_compl J.1) }
  have hmat : ∀ M K, complementOp (2 * p) p α M K = (logDerivMat false (2 * p) (p - 1) α)ᵀ (eR M) (eC K) :=
    complementOp_eq_transpose_logDeriv (by omega) α
  have hcomp_rk : (complementOp (2 * p) p α).rank = Fintype.card (SubFin (2 * p) (p + 1)) := by
    have hsub : complementOp (2 * p) p α = (logDerivMat false (2 * p) (p - 1) α)ᵀ.reindex eR.symm eC.symm := by
      ext M K; simp [Matrix.reindex_apply, hmat]
    rw [hsub, Matrix.rank_reindex, Matrix.rank_transpose]
    have hrn := LinearMap.finrank_range_add_finrank_ker (logDerivMat false (2 * p) (p - 1) α).mulVecLin
    rw [LinearMap.ker_eq_bot.mpr hL_inj, finrank_bot, add_zero, Module.finrank_pi, ← Fintype.card_congr eR] at hrn
    exact hrn
  have hsurj : Function.Surjective (complementOp (2 * p) p α).mulVecLin := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi]; exact hcomp_rk)
  refine ⟨hsurj, ?_⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (complementOp (2 * p) p α).mulVecLin
  change (complementOp (2 * p) p α).rank + _ = _ at hrn
  have hcard : ∀ j, Fintype.card (SubFin (2 * p) j) = Nat.choose (2 * p) j := fun j => by
    have heq : SubFin (2 * p) j ≃ Finset.powersetCard j (univ : Finset (Fin (2 * p))) :=
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcomp_rk, Module.finrank_pi, hcard, hcard] at hrn
  have hcat := qCatalan_eval_one p
  rw [qCatalan, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, one_mul, qBinom_eval_one, qBinom_eval_one] at hcat
  omega

private lemma wedgeMono_eval_eq_zero_of_lt {k : ℕ} (m : ℕ) (u : ExtPoly k) (T : SubNat (k + 1))
    (hT : ∀ x ∈ T.1, x < m) : wedgeMono m u T = 0 := by
  by_contra hne
  have hsum : wedgeMono m u = ∑ S ∈ u.support, u S • wedgeMonoBasis m S := by
    conv_lhs => rw [← Finsupp.sum_single u, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [wedgeMonoR_single]
  have hsupp : T ∈ (wedgeMono m u).support := Finsupp.mem_support_iff.mpr hne
  rw [hsum] at hsupp
  obtain ⟨S, _, hTS⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hsupp)
  obtain ⟨_, hTeq⟩ := mem_support_wedgeMonoBasis (Finsupp.support_smul hTS)
  have hmT : m ∈ T.1 := by rw [hTeq]; exact Finset.mem_insert_self _ _
  exact lt_irrefl m (hT m hmT)

private lemma wedgeMono_insert_top_eval {k : ℕ} (m : ℕ) (u : ExtPoly k) (SM : SubNat k)
    (hSM_lt : ∀ x ∈ SM.1, x < m) (TM : SubNat (k + 1)) (hTM : TM.1 = insert m SM.1) :
    wedgeMono m u TM = (-1 : ℂ) ^ k * u SM := by
  have hm_not : m ∉ SM.1 := fun h => lt_irrefl m (hSM_lt m h)
  have hTM_eq : TM = ⟨insert m SM.1, by rw [Finset.card_insert_of_notMem hm_not, SM.2]⟩ := Subtype.ext hTM
  rw [hTM_eq]
  have hsum : wedgeMono m u = ∑ S ∈ u.support, u S • wedgeMonoBasis m S := by
    conv_lhs => rw [← Finsupp.sum_single u, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [wedgeMonoR_single]
  rw [hsum, Finsupp.finset_sum_apply]
  have hflt : (SM.1.filter (· < m)).card = k := by
    rw [Finset.filter_true_of_mem hSM_lt, SM.2]
  by_cases hSM : SM ∈ u.support
  · rw [Finset.sum_eq_single SM]
    · simp only [Finsupp.smul_apply, smul_eq_mul, wedgeMonoBasis, dif_pos hm_not, hflt,
        Finsupp.single_eq_same, one_mul, mul_comm]
    · intro S _ hne
      simp only [Finsupp.smul_apply, smul_eq_mul, wedgeMonoBasis]
      by_cases hSn : m ∉ S.1
      · rw [dif_pos hSn]
        have hTne : (⟨insert m S.1, by rw [Finset.card_insert_of_notMem hSn, S.2]⟩ : SubNat (k + 1)) ≠
            ⟨insert m SM.1, by rw [Finset.card_insert_of_notMem hm_not, SM.2]⟩ := fun h => by
          apply hne; apply Subtype.ext
          have h1 := congrArg (fun Z : SubNat (k + 1) => Z.1.erase m) h
          dsimp only at h1; rwa [Finset.erase_insert hSn, Finset.erase_insert hm_not] at h1
        simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne hTne.symm, mul_zero]
      · rw [dif_neg hSn, Finsupp.zero_apply, mul_zero]
    · intro h; exact absurd hSM h
  · rw [Finsupp.notMem_support_iff.mp hSM, mul_zero]
    refine Finset.sum_eq_zero fun S hS => ?_
    have hne : S ≠ SM := fun h => hSM (h ▸ hS)
    simp only [Finsupp.smul_apply, smul_eq_mul, wedgeMonoBasis]
    by_cases hSn : m ∉ S.1
    · rw [dif_pos hSn]
      have hTne : (⟨insert m S.1, by rw [Finset.card_insert_of_notMem hSn, S.2]⟩ : SubNat (k + 1)) ≠
          ⟨insert m SM.1, by rw [Finset.card_insert_of_notMem hm_not, SM.2]⟩ := fun h => by
        apply hne; apply Subtype.ext
        have h1 := congrArg (fun Z : SubNat (k + 1) => Z.1.erase m) h
        dsimp only at h1; rwa [Finset.erase_insert hSn, Finset.erase_insert hm_not] at h1
      simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne hTne.symm, mul_zero]
    · rw [dif_neg hSn, Finsupp.zero_apply, mul_zero]

/-- Nilpotent companion operator `T̃_{r, Ω}^{[1]} = (⋀^{r+1} π_Ω) ∘ T̃_r^{[1]} ∘ lift`. -/
def Ttilde1Mod (Ω : ℂ[X]) (q r : ℕ) : (SubFin q r → ℂ) →ₗ[ℂ] (SubFin q (r + 1) → ℂ) :=
  (extProj Ω q (r + 1)).comp ((Ttilde1 r).comp (extLift q r))

/-- **Theorem 3.13(3b) (Exact `2 × 2` block lower-triangular decomposition of `T̃_{p, t^{2p + 1}}`).** -/
theorem theorem_3_13_part3b_block_tri {p : ℕ} (hp : 1 ≤ p) :
    let emb0 {j : ℕ} (K : SubFin (2 * p) j) : SubFin (2 * p + 1) j :=
      ⟨K.1.map Fin.castSuccEmb, by rw [Finset.card_map, K.2]⟩
    let emb1 {j : ℕ} (K : SubFin (2 * p) j) : SubFin (2 * p + 1) (j + 1) :=
      ⟨insert (Fin.last (2 * p)) (K.1.map Fin.castSuccEmb), by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, K.2]⟩
    -- (1) Top-left block = `TtildeMod (X^(2*p)) (2*p) p`
    (∀ (M : SubFin (2 * p) (p + 1)) (K : SubFin (2 * p) p),
      TtildeMod (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p (Pi.single (emb0 K) 1) (emb0 M) =
        TtildeMod (Polynomial.X ^ (2 * p)) (2 * p) p (Pi.single K 1) M) ∧
    -- (2) Top-right block = `0`
    (∀ (M : SubFin (2 * p) (p + 1)) (K : SubFin (2 * p) (p - 1)),
      TtildeMod (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p
        (Pi.single ⟨(emb1 K).1, by rw [(emb1 K).2]; omega⟩ 1) (emb0 M) = 0) ∧
    -- (3) Bottom-right block = `- Ttilde1Mod (X^(2*p)) (2*p) (p - 1)` in the left-wedge basis `t^{2p} ∧ ·` (all `p ≥ 1`)
    (∀ (M : SubFin (2 * p) p) (K : SubFin (2 * p) (p - 1)),
      (-1 : ℂ) ^ p *
        TtildeMod (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p
          ((-1 : ℂ) ^ (p - 1) • (Pi.single (⟨(emb1 K).1, by rw [(emb1 K).2]; omega⟩ : SubFin (2 * p + 1) p) (1 : ℂ) : SubFin (2 * p + 1) p → ℂ)) (emb1 M) =
        -(Ttilde1Mod (Polynomial.X ^ (2 * p)) (2 * p) (p - 1) (Pi.single K 1)
            ⟨M.1, by rw [M.2]; omega⟩)) ∧
    -- (4) Bottom-left off-diagonal block `B`: `B(t^{2p - 1} ∧ e_K) = Ttilde_{p-1}(e_K) mod t^{2p}` (all `p ≥ 1`),
    -- and `B(e_L) = 0` whenever every exponent of `L` is `< 2p - 1`
    ((∀ (M : SubFin (2 * p) p) (K : SubFin (2 * p - 1) (p - 1)),
      let K_emb : SubFin (2 * p) p :=
        ⟨insert ⟨2 * p - 1, by omega⟩ (K.1.map ⟨fun x => ⟨x.1, by have := x.2; omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩), by
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_map, Function.Embedding.coeFn_mk]; rintro ⟨x, _, hx⟩; have := congrArg Fin.val hx; dsimp only at this; omega),
            Finset.card_map, K.2]; omega⟩
      let K_2p : SubFin (2 * p) (p - 1) :=
        ⟨K.1.map ⟨fun x => ⟨x.1, by have := x.2; omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩, by
          rw [Finset.card_map, K.2]⟩
      (-1 : ℂ) ^ p *
        TtildeMod (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p
          ((-1 : ℂ) ^ (p - 1) • (Pi.single (emb0 K_emb) (1 : ℂ) : SubFin (2 * p + 1) p → ℂ)) (emb1 M) =
        TtildeMod (Polynomial.X ^ (2 * p)) (2 * p) (p - 1) (Pi.single K_2p 1) ⟨M.1, by rw [M.2]; omega⟩) ∧
     (∀ (M : SubFin (2 * p) p) (L : SubFin (2 * p) p), (∀ x ∈ L.1, x.1 < 2 * p - 1) →
      TtildeMod (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p (Pi.single (emb0 L) 1) (emb1 M) = 0)) ∧
    -- (5) Bottom-right `q`-Euler characteristic is `- X^(2*p+1) * C_p(q)`!
    (Polynomial.X ^ (p + 1) * (qBinom (2 * p) (p - 1) - qBinom (2 * p) p) =
      -(Polynomial.X ^ (2 * p + 1) * qCatalan p)) := by
  intro emb0 emb1
  have hlift_single : ∀ (q r : ℕ) (K : SubFin q r),
      extLift q r (Pi.single K 1) = Finsupp.single ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩ 1 := by
    intro q r K
    simp only [extLift, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single K]
    · simp [subFinToSubNat]
    · intro L _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ K) h
  have hproj_eval : ∀ (q r : ℕ) (ω : ExtPoly r) (M : SubFin q r),
      extProj (Polynomial.X ^ q) q r ω M = ω ⟨M.1.map Fin.valEmbedding, by rw [Finset.card_map, M.2]⟩ := by
    intro q r ω M
    conv_lhs => rw [← Finsupp.sum_single ω, Finsupp.sum, map_sum]
    rw [Finset.sum_apply]
    let S0 : SubNat r := ⟨M.1.map Fin.valEmbedding, by rw [Finset.card_map, M.2]⟩
    by_cases hS0 : S0 ∈ ω.support
    · rw [Finset.sum_eq_single S0]
      · rw [show Finsupp.single S0 (ω S0) = ω S0 • Finsupp.single S0 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
          map_smul, Pi.smul_apply, smul_eq_mul, extProj_X_pow_single, if_pos rfl, mul_one]
      · intro S _ hne
        rw [show Finsupp.single S (ω S) = ω S • Finsupp.single S 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
          map_smul, Pi.smul_apply, smul_eq_mul, extProj_X_pow_single, if_neg (fun h => hne (Subtype.ext h.symm)), mul_zero]
      · intro h; exact absurd hS0 h
    · rw [Finsupp.notMem_support_iff.mp hS0]
      refine Finset.sum_eq_zero fun S hS => ?_
      have hne : S ≠ S0 := fun h => hS0 (h ▸ hS)
      rw [show Finsupp.single S (ω S) = ω S • Finsupp.single S 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
        map_smul, Pi.smul_apply, smul_eq_mul, extProj_X_pow_single, if_neg (fun h => hne (Subtype.ext h.symm)), mul_zero]
  have hmap0 : ∀ {j : ℕ} (K : SubFin (2 * p) j), (emb0 K).1.map Fin.valEmbedding = K.1.map Fin.valEmbedding := fun K => by
    ext u; simp [emb0, Finset.mem_map]
  have hmap1 : ∀ {j : ℕ} (K : SubFin (2 * p) j),
      (emb1 K).1.map Fin.valEmbedding = insert (2 * p) (K.1.map Fin.valEmbedding) := fun K => by
    ext u; simp [emb1, Finset.mem_map, Finset.mem_insert]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Top-left block
    intro M K
    simp only [TtildeMod, LinearMap.comp_apply, hlift_single, hproj_eval]
    have hKeq : (⟨(emb0 K).1.map Fin.valEmbedding, by rw [Finset.card_map, (emb0 K).2]⟩ : SubNat p) =
        ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩ := Subtype.ext (hmap0 K)
    have hMeq : (⟨(emb0 M).1.map Fin.valEmbedding, by rw [Finset.card_map, (emb0 M).2]⟩ : SubNat (p + 1)) =
        ⟨M.1.map Fin.valEmbedding, by rw [Finset.card_map, M.2]⟩ := Subtype.ext (hmap0 M)
    rw [hKeq, hMeq]
  · -- (2) Top-right block = 0
    intro M K
    simp only [TtildeMod, LinearMap.comp_apply, hlift_single, hproj_eval]
    cases p with
    | zero => omega
    | succ p' =>
      by_cases hp' : p' = 0
      · subst hp'
        have hK0 : K.1 = ∅ := Finset.card_eq_zero.mp K.2
        have hM_not : 2 ∉ (emb0 M).1.map Fin.valEmbedding := by
          simp only [hmap0, Finset.mem_map, Fin.valEmbedding_apply]; rintro ⟨x, _, hx⟩; have := x.2; omega
        have hS1 : (⟨(emb1 K).1.map Fin.valEmbedding, by rw [Finset.card_map, (emb1 K).2]⟩ : SubNat 1) = ⟨{2}, rfl⟩ := by
          apply Subtype.ext; dsimp only; rw [hmap1, hK0]; simp
        have hS1' : (⟨(⟨(emb1 K).1, by rw [(emb1 K).2]⟩ : SubFin (2 * 1 + 1) 1).1.map Fin.valEmbedding,
            by rw [Finset.card_map, (emb1 K).2]⟩ : SubNat 1) = ⟨{2}, rfl⟩ := hS1
        rw [hS1', TtildeR_single, one_smul]
        by_contra hne
        have hsupp : (⟨(emb0 M).1.map Fin.valEmbedding, by rw [Finset.card_map, (emb0 M).2]⟩ : SubNat 2) ∈
            (TtildeBasis (R := ℂ) 1 ⟨{2}, rfl⟩).support :=
          Finsupp.mem_support_iff.mpr hne
        have hmem2 : 2 ∈ (emb0 M).1.map Fin.valEmbedding := by
          simp only [TtildeBasis, Nat.one_ne_zero, ↓reduceIte] at hsupp
          have hpow : ({2} : Finset ℕ).powerset.filter (fun A => A.card < 1) = {∅} := by decide
          rw [hpow, Finset.sum_singleton] at hsupp
          have hsh : shiftSubset (⟨{2}, rfl⟩ : SubNat 1) ∅ = some ⟨{2}, rfl⟩ := by
            unfold shiftSubset; simp
          rw [hsh] at hsupp
          have hWB := Finsupp.support_smul hsupp
          obtain ⟨_, hTeq⟩ := mem_support_wedgeMonoBasis hWB
          dsimp only at hTeq; rw [hTeq]; simp
        exact hM_not hmem2
      · let SK : SubNat p' := ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]; omega⟩
        have hnot2p : 2 * (p' + 1) ∉ SK.1 := by
          simp only [SK, Finset.mem_map, Fin.valEmbedding_apply]; rintro ⟨x, _, hx⟩; have := x.2; omega
        have hflt : (SK.1.filter (· < 2 * (p' + 1))).card = p' := by
          rw [Finset.filter_true_of_mem (fun x hx => by
            obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2), SK.2]
        have hsingle_eq : Finsupp.single (⟨(emb1 K).1.map Fin.valEmbedding, by rw [Finset.card_map, (emb1 K).2]; omega⟩ : SubNat (p' + 1)) (1 : ℂ) =
            (-1 : ℂ) ^ p' • wedgeMono (2 * (p' + 1)) (Finsupp.single SK 1) := by
          rw [wedgeMonoR_single, one_smul, wedgeMonoBasis, dif_pos hnot2p, hflt, smul_smul,
            ← pow_add, ← two_mul, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_smul]
          congr 1; apply Subtype.ext; exact hmap1 K
        rw [hsingle_eq, map_smul, theorem_3_13_part2b_top_exp (by omega : 1 ≤ p') (2 * (p' + 1)) (Finsupp.single SK 1)]
        simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.sub_apply]
        have hltM : ∀ x ∈ (emb0 M).1.map Fin.valEmbedding, x < 2 * (p' + 1) := fun x hx => by
          rw [hmap0] at hx; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2
        rw [wedgeMono_eval_eq_zero_of_lt (2 * (p' + 1) + 1) _ _ (fun x hx => by have := hltM x hx; omega),
          wedgeMono_eval_eq_zero_of_lt (2 * (p' + 1)) _ _ hltM, sub_zero, mul_zero]
  · -- (3) Bottom-right block = `- Ttilde1Mod (X^(2*p)) (2*p) (p - 1)` in the left-wedge basis `t^{2p} ∧ ·` (all `p ≥ 1`)!
    intro M K
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, TtildeMod, Ttilde1Mod, LinearMap.comp_apply,
      hlift_single, hproj_eval]
    cases p with
    | zero => omega
    | succ p' =>
      by_cases hp' : p' = 0
      · subst hp'
        have hK0 : K.1 = ∅ := Finset.card_eq_zero.mp K.2
        have hS1 : (⟨(⟨(emb1 K).1, by rw [(emb1 K).2]⟩ : SubFin (2 * 1 + 1) 1).1.map Fin.valEmbedding,
            by rw [Finset.card_map, (emb1 K).2]⟩ : SubNat 1) = ⟨{2}, rfl⟩ := by
          apply Subtype.ext; dsimp only; rw [hmap1, hK0]; simp
        have hK_nat : (⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]⟩ : SubNat 0) = ⟨∅, rfl⟩ := by
          apply Subtype.ext; dsimp only; rw [hK0]; simp
        rw [hS1, hK_nat, TtildeR_single, one_smul, Ttilde1R_single, one_smul]
        have hT1 : TtildeBasis (R := ℂ) 1 ⟨{2}, rfl⟩ = Finsupp.single ⟨{0, 2}, by decide⟩ 1 := by
          simp only [TtildeBasis, Nat.one_ne_zero, ↓reduceIte]
          have hpow : ({2} : Finset ℕ).powerset.filter (fun A => A.card < 1) = {∅} := by decide
          rw [hpow, Finset.sum_singleton]
          have hsh : shiftSubset (⟨{2}, rfl⟩ : SubNat 1) ∅ = some ⟨{2}, rfl⟩ := by unfold shiftSubset; simp
          rw [hsh]; unfold wedgeMonoBasis; dsimp only
          rw [Finset.card_empty, dif_pos (by decide : (0 : ℕ) ∉ ({2} : Finset ℕ))]
          have hflt0 : (({2} : Finset ℕ).filter (· < 0)).card = 0 := by decide
          rw [hflt0]; simp
        have hT10 : Ttilde1Basis (R := ℂ) 0 ⟨∅, rfl⟩ = Finsupp.single ⟨{0}, rfl⟩ 1 := by
          simp only [Ttilde1Basis, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty]
          have hsh : shiftSubset (⟨∅, rfl⟩ : SubNat 0) ∅ = some ⟨∅, rfl⟩ := by unfold shiftSubset; simp
          rw [hsh]; unfold wedgeMonoBasis; dsimp only
          rw [dif_pos (by simp : (0 : ℕ) ∉ (∅ : Finset ℕ))]
          simp
        rw [hT1, hT10]
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp M.2
        have hM_nat : (⟨M.1.map Fin.valEmbedding, by rw [Finset.card_map, M.2]⟩ : SubNat 1) = ⟨{u.1}, rfl⟩ := by
          apply Subtype.ext; dsimp only; rw [hu]; simp
        have hM1_nat : (⟨(emb1 M).1.map Fin.valEmbedding, by rw [Finset.card_map, (emb1 M).2]⟩ : SubNat 2) =
            ⟨{u.1, 2}, by have := u.2; rw [Finset.card_pair (by omega)]⟩ := by
          apply Subtype.ext; dsimp only; rw [hmap1, hu, Finset.map_singleton, Fin.valEmbedding_apply]
          ext x; simp [or_comm]
        rw [hM_nat, hM1_nat]
        fin_cases u
        · simp
        · have hne1 : (⟨{1, 2}, by decide⟩ : SubNat 2) ≠ ⟨{0, 2}, by decide⟩ := fun h => by
            have hv : ({1, 2} : Finset ℕ) = {0, 2} := congrArg Subtype.val h
            exact absurd (hv ▸ (by decide : (1 : ℕ) ∈ ({1, 2} : Finset ℕ))) (by decide)
          have hne0 : (⟨{1}, rfl⟩ : SubNat 1) ≠ ⟨{0}, rfl⟩ := fun h => by
            have hv : ({1} : Finset ℕ) = {0} := congrArg Subtype.val h
            exact absurd (hv ▸ (by decide : (1 : ℕ) ∈ ({1} : Finset ℕ))) (by decide)
          rw [Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne0]; simp
      · have hp'1 : 1 ≤ p' := by omega
        let SK : SubNat p' := ⟨K.1.map Fin.valEmbedding, by rw [Finset.card_map, K.2]; omega⟩
        let SM : SubNat (p' + 1) := ⟨M.1.map Fin.valEmbedding, by rw [Finset.card_map, M.2]⟩
        have hnot2pK : 2 * (p' + 1) ∉ SK.1 := by
          simp only [SK, Finset.mem_map, Fin.valEmbedding_apply]; rintro ⟨x, _, hx⟩; have := x.2; omega
        have hfltK : (SK.1.filter (· < 2 * (p' + 1))).card = p' := by
          rw [Finset.filter_true_of_mem (fun x hx => by obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2), SK.2]
        have hsingle_eq : Finsupp.single (⟨(emb1 K).1.map Fin.valEmbedding, by rw [Finset.card_map, (emb1 K).2]; omega⟩ : SubNat (p' + 1)) (1 : ℂ) =
            (-1 : ℂ) ^ p' • wedgeMono (2 * (p' + 1)) (Finsupp.single SK 1) := by
          rw [wedgeMonoR_single, one_smul, wedgeMonoBasis, dif_pos hnot2pK, hfltK, smul_smul,
            ← pow_add, ← two_mul, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_smul]
          congr 1; apply Subtype.ext; exact hmap1 K
        rw [hsingle_eq, map_smul, theorem_3_13_part2b_top_exp hp'1 (2 * (p' + 1)) (Finsupp.single SK 1)]
        simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.sub_apply]
        have hlt_M1 : ∀ x ∈ (emb1 M).1.map Fin.valEmbedding, x < 2 * (p' + 1) + 1 := fun x hx => by
          rw [hmap1] at hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · omega
          · obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hx'; rw [← hu]; simp only [Fin.valEmbedding_apply]; have := u.2; omega
        have hSM_lt : ∀ x ∈ SM.1, x < 2 * (p' + 1) := fun x hx => by
          obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2
        rw [wedgeMono_eval_eq_zero_of_lt (2 * (p' + 1) + 1) _ _ hlt_M1, zero_sub,
          wedgeMono_insert_top_eval (2 * (p' + 1)) _ SM hSM_lt _ (hmap1 M)]
        have hsq : (-1 : ℂ) ^ p' * (-1 : ℂ) ^ p' = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hsq1 : (-1 : ℂ) ^ (p' + 1) * (-1 : ℂ) ^ (p' + 1) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
        simp only [Nat.add_sub_cancel]
        calc (-1 : ℂ) ^ (p' + 1) * ((-1 : ℂ) ^ p' * ((-1 : ℂ) ^ p' * -((-1 : ℂ) ^ (p' + 1) * Ttilde1 p' (Finsupp.single SK 1) SM)))
            = -(((-1 : ℂ) ^ (p' + 1) * (-1 : ℂ) ^ (p' + 1)) * ((-1 : ℂ) ^ p' * (-1 : ℂ) ^ p') * Ttilde1 p' (Finsupp.single SK 1) SM) := by ring
          _ = -(Ttilde1 p' (Finsupp.single SK 1) SM) := by rw [hsq1, hsq, one_mul, one_mul]
  · -- (4) Bottom-left off-diagonal block `B`!
    refine ⟨?_, ?_⟩
    · intro M K K_emb K_2p
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, TtildeMod, LinearMap.comp_apply,
        hlift_single, hproj_eval]
      cases p with
      | zero => omega
      | succ p' =>
        by_cases hp' : p' = 0
        · subst hp'
          have hK0 : K.1 = ∅ := Finset.card_eq_zero.mp K.2
          have hKemb_nat : (⟨(emb0 K_emb).1.map Fin.valEmbedding, by rw [Finset.card_map, (emb0 K_emb).2]⟩ : SubNat 1) = ⟨{1}, rfl⟩ := by
            apply Subtype.ext; dsimp only; rw [hmap0]; simp [K_emb, hK0]
          rw [hKemb_nat, TtildeR_single, one_smul, TtildeR_single, one_smul]
          have hT0 : TtildeBasis (R := ℂ) 0 ⟨K_2p.1.map Fin.valEmbedding, by rw [Finset.card_map, K_2p.2]⟩ = 0 := by
            simp [TtildeBasis]
          rw [hT0, Finsupp.zero_apply]
          have hT1 : TtildeBasis (R := ℂ) 1 ⟨{1}, rfl⟩ = Finsupp.single ⟨{0, 1}, by decide⟩ 1 := by
            simp only [TtildeBasis, Nat.one_ne_zero, ↓reduceIte]
            have hpow : ({1} : Finset ℕ).powerset.filter (fun A => A.card < 1) = {∅} := by decide
            rw [hpow, Finset.sum_singleton]
            have hsh : shiftSubset (⟨{1}, rfl⟩ : SubNat 1) ∅ = some ⟨{1}, rfl⟩ := by unfold shiftSubset; simp
            rw [hsh]; unfold wedgeMonoBasis; dsimp only
            rw [Finset.card_empty, dif_pos (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ))]
            have hflt0 : (({1} : Finset ℕ).filter (· < 0)).card = 0 := by decide
            rw [hflt0]; simp
          rw [hT1]
          have hne2 : (⟨(emb1 M).1.map Fin.valEmbedding, by rw [Finset.card_map, (emb1 M).2]⟩ : SubNat 2) ≠
              ⟨{0, 1}, by decide⟩ := fun h => by
            have hv : (emb1 M).1.map Fin.valEmbedding = {0, 1} := congrArg Subtype.val h
            have h2m : 2 ∈ (emb1 M).1.map Fin.valEmbedding := by rw [hmap1]; exact Finset.mem_insert_self _ _
            rw [hv] at h2m
            exact absurd h2m (by decide)
          rw [Finsupp.single_eq_of_ne hne2]; simp
        · have hp'1 : 1 ≤ p' := by omega
          let SK : SubNat p' := ⟨K_2p.1.map Fin.valEmbedding, by rw [Finset.card_map, K_2p.2]; omega⟩
          let SM : SubNat (p' + 1) := ⟨M.1.map Fin.valEmbedding, by rw [Finset.card_map, M.2]⟩
          have hSK_lt : ∀ x ∈ SK.1, x < 2 * (p' + 1) - 1 := fun x hx => by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
            obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hu
            exact v.2
          have hnot1 : 2 * (p' + 1) - 1 ∉ SK.1 := fun h => by have := hSK_lt _ h; omega
          have hfltK : (SK.1.filter (· < 2 * (p' + 1) - 1)).card = p' := by
            rw [Finset.filter_true_of_mem hSK_lt, SK.2]
          have hmap_Kemb : (emb0 K_emb).1.map Fin.valEmbedding = insert (2 * (p' + 1) - 1) SK.1 := by
            rw [hmap0]; ext u
            simp only [K_emb, SK, K_2p, Finset.mem_map, Finset.mem_insert, Fin.valEmbedding_apply,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨x, rfl | ⟨v, hv, rfl⟩, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨⟨v.1, by have := v.2; omega⟩, ⟨v, hv, rfl⟩, rfl⟩
            · rintro (rfl | ⟨x, ⟨v, hv, rfl⟩, rfl⟩)
              · exact ⟨⟨2 * (p' + 1) - 1, by omega⟩, Or.inl rfl, rfl⟩
              · exact ⟨⟨v.1, by have := v.2; omega⟩, Or.inr ⟨v, hv, rfl⟩, rfl⟩
          have hsingle_eq : Finsupp.single (⟨(emb0 K_emb).1.map Fin.valEmbedding, by rw [Finset.card_map, (emb0 K_emb).2]⟩ : SubNat (p' + 1)) (1 : ℂ) =
              (-1 : ℂ) ^ p' • wedgeMono (2 * (p' + 1) - 1) (Finsupp.single SK 1) := by
            rw [wedgeMonoR_single, one_smul, wedgeMonoBasis, dif_pos hnot1, hfltK, smul_smul,
              ← pow_add, ← two_mul, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_smul]
            congr 1; apply Subtype.ext; exact hmap_Kemb
          rw [hsingle_eq, map_smul, theorem_3_13_part2b_top_exp hp'1 (2 * (p' + 1) - 1) (Finsupp.single SK 1)]
          simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.sub_apply,
            show 2 * (p' + 1) - 1 + 1 = 2 * (p' + 1) by omega]
          have hw2_zero : wedgeMono (2 * (p' + 1) - 1) (Ttilde1 p' (Finsupp.single SK 1))
              ⟨(emb1 M).1.map Fin.valEmbedding, by rw [Finset.card_map, (emb1 M).2]⟩ = 0 := by
            by_contra hne
            have hsum : wedgeMono (2 * (p' + 1) - 1) (Ttilde1 p' (Finsupp.single SK 1)) =
                ∑ S ∈ (Ttilde1 p' (Finsupp.single SK 1)).support, (Ttilde1 p' (Finsupp.single SK 1) S) • wedgeMonoBasis (2 * (p' + 1) - 1) S := by
              conv_lhs => rw [← Finsupp.sum_single (Ttilde1 p' _), Finsupp.sum, map_sum]
              exact Finset.sum_congr rfl fun S _ => by rw [wedgeMonoR_single]
            have hsupp : (⟨(emb1 M).1.map Fin.valEmbedding, by rw [Finset.card_map, (emb1 M).2]⟩ : SubNat (p' + 2)) ∈ (wedgeMono (2 * (p' + 1) - 1) _).support :=
              Finsupp.mem_support_iff.mpr hne
            rw [hsum] at hsupp
            obtain ⟨S, hSsupp, hTS⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hsupp)
            have hS_lt : ∀ x ∈ S.1, x ≤ 2 * (p' + 1) - 1 := by
              rw [Ttilde1R_single, one_smul] at hSsupp
              unfold Ttilde1Basis at hSsupp
              obtain ⟨A, _, hAS⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hSsupp)
              have hAS' := Finsupp.support_smul hAS
              cases hsh : shiftSubset SK A with
              | none => rw [hsh] at hAS'; simp at hAS'
              | some S' =>
                rw [hsh] at hAS'
                obtain ⟨_, hSeq⟩ := mem_support_wedgeMonoBasis hAS'
                have hS'_def := shiftSubset_some_val hsh
                intro x hx; rw [hSeq] at hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · omega
                · rw [hS'_def] at hx'; obtain ⟨y, hySK, rfl⟩ := Finset.mem_image.mp hx'
                  have := hSK_lt y hySK; split_ifs <;> omega
            obtain ⟨_, hTeq⟩ := mem_support_wedgeMonoBasis (Finsupp.support_smul hTS)
            dsimp only at hTeq
            have hmem2p : 2 * (p' + 1) ∈ (emb1 M).1.map Fin.valEmbedding := by rw [hmap1]; exact Finset.mem_insert_self _ _
            rw [hTeq] at hmem2p
            rcases Finset.mem_insert.mp hmem2p with h2p | h2p'
            · omega
            · have := hS_lt _ h2p'; omega
          have hSM_lt : ∀ x ∈ SM.1, x < 2 * (p' + 1) := fun x hx => by
            obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2
          rw [hw2_zero, sub_zero, wedgeMono_insert_top_eval (2 * (p' + 1)) _ SM hSM_lt _ (hmap1 M)]
          have hsq : (-1 : ℂ) ^ p' * (-1 : ℂ) ^ p' = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
          have hsq1 : (-1 : ℂ) ^ (p' + 1) * (-1 : ℂ) ^ (p' + 1) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
          simp only [Nat.add_sub_cancel]
          calc (-1 : ℂ) ^ (p' + 1) * ((-1 : ℂ) ^ p' * ((-1 : ℂ) ^ p' * ((-1 : ℂ) ^ (p' + 1) * Ttilde p' (Finsupp.single SK 1) SM)))
              = ((-1 : ℂ) ^ (p' + 1) * (-1 : ℂ) ^ (p' + 1)) * ((-1 : ℂ) ^ p' * (-1 : ℂ) ^ p') * Ttilde p' (Finsupp.single SK 1) SM := by ring
            _ = Ttilde p' (Finsupp.single SK 1) SM := by rw [hsq1, hsq, one_mul, one_mul]
    · intro M L hLlt
      simp only [TtildeMod, LinearMap.comp_apply, hlift_single, hproj_eval, TtildeR_single, one_smul]
      by_contra hne
      have hsupp : (⟨(emb1 M).1.map Fin.valEmbedding, by rw [Finset.card_map, (emb1 M).2]⟩ : SubNat (p + 1)) ∈
          (TtildeBasis (R := ℂ) p ⟨(emb0 L).1.map Fin.valEmbedding, by rw [Finset.card_map, (emb0 L).2]⟩).support :=
        Finsupp.mem_support_iff.mpr hne
      unfold TtildeBasis at hsupp
      rw [if_neg (by omega : p ≠ 0)] at hsupp
      obtain ⟨A, hAflt, hAS⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hsupp)
      have hAS' := Finsupp.support_smul hAS
      cases hsh : shiftSubset (⟨(emb0 L).1.map Fin.valEmbedding, by rw [Finset.card_map, (emb0 L).2]⟩ : SubNat p) A with
      | none => rw [hsh] at hAS'; simp at hAS'
      | some S' =>
        rw [hsh] at hAS'
        obtain ⟨_, hTeq⟩ := mem_support_wedgeMonoBasis hAS'
        dsimp only at hTeq
        have hS'_def := shiftSubset_some_val hsh
        have hmem2p : 2 * p ∈ (emb1 M).1.map Fin.valEmbedding := by rw [hmap1]; exact Finset.mem_insert_self _ _
        rw [hTeq] at hmem2p
        rcases Finset.mem_insert.mp hmem2p with h2p | h2p'
        · omega
        · rw [hS'_def] at h2p'
          obtain ⟨y, hyL, hyEq⟩ := Finset.mem_image.mp h2p'
          dsimp only at hyL
          rw [hmap0] at hyL
          obtain ⟨u, huL, rfl⟩ := Finset.mem_map.mp hyL
          simp only [Fin.valEmbedding_apply] at hyEq
          have := hLlt u huL; split_ifs at hyEq <;> omega
  · -- (5) Bottom-right `q`-Euler characteristic
    have hsym : qBinom (2 * p) (p - 1) = qBinom (2 * p) (p + 1) := by
      have := qBinom_symm (n := 2 * p) (k := p + 1) (by omega)
      simpa [show 2 * p - (p + 1) = p - 1 by omega] using this
    have hmul := qBinom_mul_identity (n := 2 * p) (k := p) (by omega)
    rw [show 2 * p - p = p by omega] at hmul
    rw [hsym, qCatalan]
    have hpow : (Polynomial.X : ℤ[X]) ^ (2 * p + 1) = Polynomial.X ^ (p + 1) * Polynomial.X ^ p := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    linear_combination Polynomial.X ^ (p + 1) * hmul

/-! ## Section 3(c): Wedge-Adjoint Operator `S_{p, t^{2p + 1}}`, Hilbert Duality, and `p = 2` Non-Conjugacy -/

/-- Complement `Kᶜ ∈ SubFin (2p + 1) (p + 1)` of `K ∈ SubFin (2p + 1) p`. -/
def complSubFin {p : ℕ} (K : SubFin (2 * p + 1) p) : SubFin (2 * p + 1) (p + 1) :=
  ⟨K.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, K.2]; omega⟩

lemma complSubFin_bijective (p : ℕ) : Function.Bijective (@complSubFin p) := by
  refine ⟨fun K₁ K₂ h => Subtype.ext ?_, fun M => ⟨⟨M.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, M.2]; omega⟩, Subtype.ext (compl_compl M.1)⟩⟩
  have h1 : K₁.1ᶜ = K₂.1ᶜ := congrArg Subtype.val h
  have h2 := congrArg (compl : Finset (Fin (2 * p + 1)) → Finset (Fin (2 * p + 1))) h1
  simpa only [compl_compl] using h2

/-- Complementary degree duality: `d(K) + d'(Kᶜ) = p^2 + p + 1`. -/
lemma degSubFin_add_compl (p : ℕ) (K : SubFin (2 * p + 1) p) :
    degSubFin K + (degSubFin (complSubFin K) + 1) = p ^ 2 + p + 1 := by
  have hsum_all : ∑ x : Fin (2 * p + 1), x.1 = p * (2 * p + 1) := by
    rw [sum_fin_val (2 * p + 1)]
    have h2 : (2 * p + 1) * (2 * p + 1 - 1) = 2 * (p * (2 * p + 1)) := by
      rw [show 2 * p + 1 - 1 = 2 * p by omega]; ring
    rw [h2, Nat.mul_div_cancel_left _ (by norm_num)]
  have hsplit : (∑ x ∈ K.1, x.1) + (∑ x ∈ K.1ᶜ, x.1) = ∑ x : Fin (2 * p + 1), x.1 := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hge1 : p * (p - 1) / 2 ≤ ∑ x ∈ K.1, x.1 := sum_subFin_ge K
  have hge2 : (p + 1) * p / 2 ≤ ∑ x ∈ K.1ᶜ, x.1 := by
    have := sum_subFin_ge (complSubFin K)
    simpa only [complSubFin, Nat.add_sub_cancel] using this
  have htri : p * (p - 1) / 2 + (p + 1) * p / 2 = p ^ 2 := by
    cases p with
    | zero => norm_num
    | succ m =>
      have h1 : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      have h2 : 2 ∣ (m + 2) * (m + 1) := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
        · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      have hsub : m + 1 - 1 = m := rfl
      rw [hsub, ha, hb, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
      nlinarith
  simp only [degSubFin, complSubFin]
  have hsq : p * (2 * p + 1) = 2 * p ^ 2 + p := by ring
  have hsub1 : p + 1 - 1 = p := Nat.add_sub_cancel p 1
  rw [hsub1]
  omega

/-- Nondegenerate wedge pairing `⟨α, β⟩` between `Λ^p A_{2p + 1}` and `Λ^{p + 1} A_{2p + 1}`
normalized by the top form `t^0 ∧ t^1 ∧ ⋯ ∧ t^{2p}` (equivalently `(-1)^{p(2p+1)}` times `t^{2p} ∧ ⋯ ∧ t^0`). -/
def wedgePair (p : ℕ) (α : SubFin (2 * p + 1) p → ℂ) (β : SubFin (2 * p + 1) (p + 1) → ℂ) : ℂ :=
  ∑ K : SubFin (2 * p + 1) p, (-1 : ℂ) ^ degSubFin K * α K * β (complSubFin K)

/-- Matrix of `1 - u M_t` on `A_{2p + 1}` over `ℂ[u]` (with polynomial variable `X = u`). -/
def matPhi (p : ℕ) : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℂ[X] :=
  fun i j => if i = j then 1 else if i.1 = j.1 + 1 then -Polynomial.X else 0

/-- Explicit inverse `(1 - u M_t)^{-1}` on `A_{2p + 1}` over `ℂ[u]`. -/
def matPsi (p : ℕ) : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℂ[X] :=
  fun i j => if j ≤ i then Polynomial.X ^ (i.1 - j.1) else 0

/-- Coefficient vector of `(1 - u t)^{-2} = ∑_i (i + 1) u^i t^i` in `A_{2p + 1}[u]`. -/
def vecV2 (p : ℕ) : Fin (2 * p + 1) → ℂ[X] :=
  fun i => ((i.1 + 1 : ℕ) : ℂ[X]) * Polynomial.X ^ i.1

/-- Coefficient vector of `(1 - u t)^{-3} = ∑_i C(i + 2, 2) u^i t^i` in `A_{2p + 1}[u]`. -/
def vecV3 (p : ℕ) : Fin (2 * p + 1) → ℂ[X] :=
  fun i => ((Nat.choose (i.1 + 2) 2 : ℕ) : ℂ[X]) * Polynomial.X ^ i.1

lemma matPsi_mul_matPhi (p : ℕ) : matPsi p * matPhi p = 1 := by
  apply Matrix.ext; intro i k
  simp only [Matrix.mul_apply, matPsi, matPhi, Matrix.one_apply]
  by_cases hki : k ≤ i
  · by_cases heq : i = k
    · subst heq
      rw [if_pos rfl, Finset.sum_eq_single i]
      · simp
      · intro j _ hne
        by_cases hji : j ≤ i
        · have hne2 : j.1 ≠ i.1 + 1 := by have : j.1 ≤ i.1 := hji; omega
          simp [hji, hne, hne2]
        · simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [if_neg heq]
      have hlt : k.1 < i.1 := lt_of_le_of_ne hki (fun h => heq (Fin.ext h.symm))
      let k1 : Fin (2 * p + 1) := ⟨k.1 + 1, by have := i.2; omega⟩
      have hne_k1 : k ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp [k1] at this; omega
      have hsum : ∑ j : Fin (2 * p + 1),
            (if j ≤ i then Polynomial.X ^ (i.1 - j.1) else 0) *
              (if j = k then (1 : ℂ[X]) else if j.1 = k.1 + 1 then -Polynomial.X else 0) =
          Polynomial.X ^ (i.1 - k.1) * 1 + Polynomial.X ^ (i.1 - k1.1) * (-Polynomial.X) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({k, k1} : Finset (Fin (2 * p + 1))))]
        · rw [Finset.sum_pair hne_k1]
          have hk1_le : k1 ≤ i := Fin.mk_le_mk.mpr (by omega)
          simp only [hki, hk1_le, ↓reduceIte, hne_k1.symm, k1]
        · intro j _ hnot
          have h1 : j ≠ k := fun h => hnot (by simp [h])
          have h2 : j.1 ≠ k.1 + 1 := fun h => hnot (by
            have : j = k1 := Fin.ext h
            simp [this])
          simp [h1, h2]
      rw [hsum]
      have hexp : i.1 - k.1 = (i.1 - k1.1) + 1 := by dsimp [k1]; omega
      rw [hexp, pow_succ]; ring
  · have hne : i ≠ k := fun h => hki (h ▸ le_rfl)
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hji : j ≤ i
    · have h1 : j ≠ k := fun h => hki (h ▸ hji)
      have h2 : j.1 ≠ k.1 + 1 := by have : j.1 ≤ i.1 := hji; have : i.1 < k.1 := not_le.mp hki; omega
      simp [hji, h1, h2]
    · simp [hji]

lemma matPsi_det (p : ℕ) : (matPsi p).det = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular (fun i j hlt => by
    have hlt' : j < i := hlt
    simp [Matrix.transpose_apply, matPsi, not_le.mpr hlt'])]
  exact Finset.prod_eq_one fun i _ => by simp [matPsi]

lemma matPsi_mulVec_vecV2 (p : ℕ) : (matPsi p).mulVec (vecV2 p) = vecV3 p := by
  funext i
  simp only [Matrix.mulVec, dotProduct, matPsi, vecV2, vecV3]
  have hsum : ∑ j : Fin (2 * p + 1), (if j ≤ i then Polynomial.X ^ (i.1 - j.1) else 0) *
        (((j.1 + 1 : ℕ) : ℂ[X]) * Polynomial.X ^ j.1) =
      ((∑ t ∈ Finset.range (i.1 + 1), (t + 1) : ℕ) : ℂ[X]) * Polynomial.X ^ i.1 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j : Fin (2 * p + 1) => j ≤ i))]
    · rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_bij (fun j _ => j.1)
        (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
        (fun _ _ _ _ h => Fin.ext h)
        (fun t ht => ⟨⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) (Nat.succ_le_of_lt i.2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp ht)⟩, rfl⟩)
        (fun j hj => by
          have hle : j ≤ i := (Finset.mem_filter.mp hj).2
          rw [if_pos hle, mul_left_comm, ← pow_add, Nat.sub_add_cancel hle])
    · intro j _ hnot
      have : ¬ j ≤ i := by simpa using hnot
      rw [if_neg this, zero_mul]
  rw [hsum]
  congr 1
  have htri : ∀ n : ℕ, ∑ t ∈ Finset.range (n + 1), (t + 1) = Nat.choose (n + 2) 2 := by
    intro n; induction n with
    | zero => decide
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      change Nat.choose (n + 2) 2 + (n + 2) = Nat.choose (n + 3) 2
      rw [show n + 3 = (n + 2) + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl,
        Nat.choose_succ_succ (n + 2) 1, Nat.choose_one_right]; ring
  rw [htri i.1]

/-- `(p + 1) × (p + 1)` polynomial submatrix representing `(1 - u t)^{-2} ∧ Λ^p(1 - u M_t)(e_L)`
at target `(p + 1)`-subset `M`. -/
def matT_sub (p : ℕ) (L : SubFin (2 * p + 1) p) (M : SubFin (2 * p + 1) (p + 1)) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ[X] :=
  fun i j =>
    let m := M.1.orderEmbOfFin M.2 i
    Fin.cases (vecV2 p m) (fun k => matPhi p m (L.1.orderEmbOfFin L.2 k)) j

/-- `(p + 1) × (p + 1)` polynomial submatrix representing `(1 - u t)^{-3} ∧ Λ^p(1 - u M_t)^{-1}(e_K)`
at target `(p + 1)`-subset `M`. -/
def matS_sub (p : ℕ) (K : SubFin (2 * p + 1) p) (M : SubFin (2 * p + 1) (p + 1)) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ[X] :=
  fun i j =>
    let m := M.1.orderEmbOfFin M.2 i
    Fin.cases (vecV3 p m) (fun k => matPsi p m (K.1.orderEmbOfFin K.2 k)) j

/-- Explicit wedge-adjoint operator `S_{p, t^{2p + 1}} : Λ^p A_{2p + 1} → Λ^{p + 1} A_{2p + 1}`,
given by `(-1)^p [u^{p - 1}]((1 - u t)^{-3} ∧ Λ^p(1 - u M_t)^{-1}(ω))`. -/
def wedgeAdjoint (p : ℕ) : (SubFin (2 * p + 1) p → ℂ) →ₗ[ℂ] (SubFin (2 * p + 1) (p + 1) → ℂ) where
  toFun α M := ∑ K : SubFin (2 * p + 1) p, α K * ((-1 : ℂ) ^ p * (matS_sub p K M).det.coeff (p - 1))
  map_add' α β := by ext M; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c α := by
    ext M; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The permutation placing elements of `K` (in increasing order) into `0..p-1` and `Kᶜ` into `p..2p`. -/
private def splitPerm (p : ℕ) (K : SubFin (2 * p + 1) p) : Equiv.Perm (Fin (2 * p + 1)) :=
  Equiv.ofBijective
    (fun j : Fin (2 * p + 1) =>
      if h : j.1 < p then K.1.orderEmbOfFin K.2 ⟨j.1, h⟩
      else (complSubFin K).1.orderEmbOfFin (complSubFin K).2 ⟨j.1 - p, by have := j.2; omega⟩)
    (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro a b hab
      by_cases ha : a.1 < p <;> by_cases hb : b.1 < p
      · simp only [ha, hb, ↓reduceDIte] at hab
        have := congrArg Fin.val ((K.1.orderEmbOfFin K.2).injective hab); exact Fin.ext this
      · simp only [ha, hb, ↓reduceDIte] at hab
        have h1 : K.1.orderEmbOfFin K.2 ⟨a.1, ha⟩ ∈ K.1 := Finset.orderEmbOfFin_mem K.1 K.2 _
        have h2 : (complSubFin K).1.orderEmbOfFin (complSubFin K).2 ⟨b.1 - p, by have := b.2; omega⟩ ∈ K.1ᶜ :=
          Finset.orderEmbOfFin_mem (complSubFin K).1 (complSubFin K).2 _
        exact absurd (hab ▸ h1) (Finset.mem_compl.mp h2)
      · simp only [ha, hb, ↓reduceDIte] at hab
        have h1 : (complSubFin K).1.orderEmbOfFin (complSubFin K).2 ⟨a.1 - p, by have := a.2; omega⟩ ∈ K.1ᶜ :=
          Finset.orderEmbOfFin_mem (complSubFin K).1 (complSubFin K).2 _
        have h2 : K.1.orderEmbOfFin K.2 ⟨b.1, hb⟩ ∈ K.1 := Finset.orderEmbOfFin_mem K.1 K.2 _
        exact absurd (hab.symm ▸ h2) (Finset.mem_compl.mp h1)
      · simp only [ha, hb, ↓reduceDIte] at hab
        have := congrArg Fin.val (((complSubFin K).1.orderEmbOfFin (complSubFin K).2).injective hab)
        dsimp only at this; exact Fin.ext (by omega))

/-- Exact sign of `splitPerm p K`: `sign (splitPerm p K) = (-1)^(degSubFin K)`. -/
private lemma sign_splitPerm {R : Type*} [CommRing R] (p : ℕ) (K : SubFin (2 * p + 1) p) :
    ((Equiv.Perm.sign (splitPerm p K) : ℤ) : R) = (-1 : R) ^ degSubFin K := by
  -- Strong induction on `d = degSubFin K` via adjacent transposition `Equiv.swap a (a - 1)`!
  suffices h : ∀ d : ℕ, ∀ K : SubFin (2 * p + 1) p, degSubFin K = d →
      ((Equiv.Perm.sign (splitPerm p K) : ℤ) : R) = (-1 : R) ^ d from h (degSubFin K) K rfl
  intro d
  induction d with
  | zero =>
    intro K hK0
    -- `degSubFin K = 0` forces `K = {0, ..., p - 1}` and `splitPerm p K = 1`!
    have hge : ∀ i : Fin p, i.1 ≤ (K.1.orderEmbOfFin K.2 i).1 :=
      strictMono_ge_val (K.1.orderEmbOfFin K.2).strictMono
    have hsum_ord : ∑ i : Fin p, (K.1.orderEmbOfFin K.2 i).1 = ∑ x ∈ K.1, x.1 :=
      Finset.sum_bij (fun i _ => K.1.orderEmbOfFin K.2 i) (fun i _ => Finset.orderEmbOfFin_mem K.1 K.2 i)
        (fun _ _ _ _ h => (K.1.orderEmbOfFin K.2).injective h)
        (fun x hx => by
          have hm : x ∈ Set.range (K.1.orderEmbOfFin K.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨i, rfl⟩ := hm; exact ⟨i, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    have hsum_id : ∑ i : Fin p, i.1 = p * (p - 1) / 2 := sum_fin_val p
    have hsum_eq : ∑ i : Fin p, (K.1.orderEmbOfFin K.2 i).1 = ∑ i : Fin p, i.1 := by
      simp only [degSubFin] at hK0
      have hle : ∑ i : Fin p, i.1 ≤ ∑ i : Fin p, (K.1.orderEmbOfFin K.2 i).1 := Finset.sum_le_sum fun i _ => hge i
      omega
    have heq_ord : ∀ i : Fin p, (K.1.orderEmbOfFin K.2 i).1 = i.1 := fun i => by
      by_contra hne
      have hgt : i.1 < (K.1.orderEmbOfFin K.2 i).1 := lt_of_le_of_ne (hge i) (Ne.symm hne)
      have hlt_sum : ∑ j : Fin p, j.1 < ∑ j : Fin p, (K.1.orderEmbOfFin K.2 j).1 :=
        Finset.sum_lt_sum (fun j _ => hge j) ⟨i, Finset.mem_univ i, hgt⟩
      omega
    have hK_mem : ∀ x : Fin (2 * p + 1), x ∈ K.1 ↔ x.1 < p := fun x => by
      constructor
      · intro hx
        have hm : x ∈ Set.range (K.1.orderEmbOfFin K.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨i, rfl⟩ := hm; rw [heq_ord i]; exact i.2
      · intro hlt
        have hmem := Finset.orderEmbOfFin_mem K.1 K.2 ⟨x.1, hlt⟩
        have heq : K.1.orderEmbOfFin K.2 ⟨x.1, hlt⟩ = x := Fin.ext (heq_ord ⟨x.1, hlt⟩)
        rwa [heq] at hmem
    have hKc_ord : ∀ i : Fin (p + 1), ((complSubFin K).1.orderEmbOfFin (complSubFin K).2 i).1 = p + i.1 := by
      have hsm : StrictMono (fun i : Fin (p + 1) => (⟨p + i.1, by have := i.2; omega⟩ : Fin (2 * p + 1))) :=
        fun a b hab => Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab; omega)
      have hmem : ∀ i : Fin (p + 1), (⟨p + i.1, by have := i.2; omega⟩ : Fin (2 * p + 1)) ∈ (complSubFin K).1 := fun i => by
        simp [complSubFin, Finset.mem_compl, hK_mem]
      have hu := Finset.orderEmbOfFin_unique (complSubFin K).2 hmem hsm
      intro i; exact congrArg Fin.val (congrFun hu i).symm
    have h1 : splitPerm p K = 1 := by
      ext j; simp only [splitPerm, Equiv.ofBijective_apply, Equiv.Perm.one_apply]
      by_cases hj : j.1 < p
      · rw [dif_pos hj, heq_ord ⟨j.1, hj⟩]
      · rw [dif_neg hj, hKc_ord ⟨j.1 - p, by have := j.2; omega⟩]; dsimp only; omega
    rw [h1, map_one]; simp
  | succ d ih =>
    intro K hKd
    -- Find an element `a ∈ K` with `a.1 > 0` and `a - 1 ∉ K`!
    have hex : ∃ a : Fin (2 * p + 1), a ∈ K.1 ∧ 0 < a.1 ∧ (⟨a.1 - 1, by have := a.2; omega⟩ : Fin (2 * p + 1)) ∉ K.1 := by
      by_contra hnone; push_neg at hnone
      -- If `K` is downward closed, then `K = {0, ..., p - 1}`, giving `degSubFin K = 0`!
      have hdown_k : ∀ (k m : ℕ) (hn : m + k < 2 * p + 1),
          (⟨m + k, hn⟩ : Fin (2 * p + 1)) ∈ K.1 → (⟨m, by omega⟩ : Fin (2 * p + 1)) ∈ K.1 := by
        intro k; induction k with
        | zero => intro m _ hmem; simpa using hmem
        | succ k ihk =>
          intro m hn hmem
          have h1 := hnone ⟨m + (k + 1), hn⟩ hmem (Nat.succ_pos _)
          have h2 : (⟨m + k, by omega⟩ : Fin (2 * p + 1)) ∈ K.1 := by
            convert h1 using 1
          exact ihk m (by omega) h2
      have hdown : ∀ (n : ℕ) (hn : n < 2 * p + 1), (⟨n, hn⟩ : Fin (2 * p + 1)) ∈ K.1 →
          ∀ (m : ℕ) (hm : m ≤ n), (⟨m, lt_of_le_of_lt hm hn⟩ : Fin (2 * p + 1)) ∈ K.1 := by
        intro n hn hmem m hm
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        exact hdown_k k m hn hmem
      have hlt_p : ∀ x ∈ K.1, x.1 < p := fun x hx => by
        by_contra hge; push_neg at hge
        have hsub : (Finset.univ.filter fun y : Fin (2 * p + 1) => y.1 ≤ p) ⊆ K.1 := fun y hy =>
          hdown x.1 x.2 hx y.1 (le_trans (Finset.mem_filter.mp hy).2 hge)
        have hcard_le := Finset.card_le_card hsub
        have hcard_f : (Finset.univ.filter fun y : Fin (2 * p + 1) => y.1 ≤ p).card = p + 1 := by
          have heq : (Finset.univ.filter fun y : Fin (2 * p + 1) => y.1 ≤ p) =
              (Finset.range (p + 1)).attach.image fun t => ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩ := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun h => ⟨y.1, by omega, Fin.ext rfl⟩, fun ⟨t, ht, he⟩ => by rw [← he]; dsimp only; omega⟩
          rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
        rw [hcard_f, K.2] at hcard_le; omega
      have hK_eq : K.1 = Finset.univ.filter fun y : Fin (2 * p + 1) => y.1 < p := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_p x hx⟩) ?_
        have hcard_f : (Finset.univ.filter fun y : Fin (2 * p + 1) => y.1 < p).card = p := by
          have heq : (Finset.univ.filter fun y : Fin (2 * p + 1) => y.1 < p) =
              (Finset.range p).attach.image fun t => ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩ := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun h => ⟨y.1, h, Fin.ext rfl⟩, fun ⟨t, ht, he⟩ => by rw [← he]; exact ht⟩
          rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
        rw [hcard_f, K.2]
      have hsumK : ∑ x ∈ K.1, x.1 = p * (p - 1) / 2 := by
        rw [hK_eq]
        have h1 : ∑ x ∈ Finset.univ.filter (fun y : Fin (2 * p + 1) => y.1 < p), x.1 = ∑ t ∈ Finset.range p, t :=
          Finset.sum_bij (fun x _ => x.1) (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩) (fun _ _ => rfl)
        rw [h1]; have := Finset.sum_range_id_mul_two p; omega
      simp only [degSubFin, hsumK, Nat.sub_self] at hKd; omega
    obtain ⟨a, haK, ha_pos, ha1_not⟩ := hex
    let a1 : Fin (2 * p + 1) := ⟨a.1 - 1, by have := a.2; omega⟩
    have ha_ne : a ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp [a1] at this; omega
    let K' : SubFin (2 * p + 1) p :=
      ⟨insert a1 (K.1.erase a), by
        rw [Finset.card_insert_of_notMem (fun h => ha1_not (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem haK, K.2]; omega⟩
    have hK'_deg : degSubFin K' = d := by
      have hsumK' : ∑ x ∈ K'.1, x.1 + 1 = ∑ x ∈ K.1, x.1 := by
        simp only [K']
        rw [Finset.sum_insert (fun h => ha1_not (Finset.mem_of_mem_erase h))]
        have hK_ins : K.1 = insert a (K.1.erase a) := (Finset.insert_erase haK).symm
        conv_rhs => rw [hK_ins, Finset.sum_insert (Finset.notMem_erase a K.1)]
        dsimp [a1]; omega
      simp only [degSubFin] at hKd ⊢; omega
    -- Show `splitPerm p K = Equiv.swap a a1 * splitPerm p K'`!
    have hswap_K : ∀ x : Fin (2 * p + 1), Equiv.swap a a1 x ∈ K.1 ↔ x ∈ K'.1 := fun x => by
      by_cases hxa : x = a
      · subst hxa
        simp only [Equiv.swap_apply_left, K', Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun h => absurd h ha1_not, fun h => h.elim (fun h' => absurd h' ha_ne) (fun h' => absurd rfl h'.1)⟩
      · by_cases hxa1 : x = a1
        · subst hxa1; simp [K', haK]
        · simp [Equiv.swap_apply_of_ne_of_ne hxa hxa1, K', hxa, hxa1]
    have hswap_ordK : ∀ i : Fin p,
        Equiv.swap a a1 (K'.1.orderEmbOfFin K'.2 i) = K.1.orderEmbOfFin K.2 i := by
      have hsm : StrictMono (fun i : Fin p => Equiv.swap a a1 (K'.1.orderEmbOfFin K'.2 i)) := by
        intro i j hij; dsimp only
        have hlt : (K'.1.orderEmbOfFin K'.2 i).1 < (K'.1.orderEmbOfFin K'.2 j).1 := (K'.1.orderEmbOfFin K'.2).strictMono hij
        have hni : K'.1.orderEmbOfFin K'.2 i ≠ a := fun h => by
          have hm := Finset.orderEmbOfFin_mem K'.1 K'.2 i; rw [h] at hm
          rcases Finset.mem_insert.mp hm with h' | h'
          · exact ha_ne h'
          · exact Finset.notMem_erase a K.1 h'
        have hnj : K'.1.orderEmbOfFin K'.2 j ≠ a := fun h => by
          have hm := Finset.orderEmbOfFin_mem K'.1 K'.2 j; rw [h] at hm
          rcases Finset.mem_insert.mp hm with h' | h'
          · exact ha_ne h'
          · exact Finset.notMem_erase a K.1 h'
        have ha1_val : a1.1 = a.1 - 1 := rfl
        by_cases hi1 : K'.1.orderEmbOfFin K'.2 i = a1
        · rw [hi1, Equiv.swap_apply_right]
          have hj1 : K'.1.orderEmbOfFin K'.2 j ≠ a1 := fun h => by rw [hi1, h] at hlt; omega
          rw [Equiv.swap_apply_of_ne_of_ne hnj hj1]
          rw [hi1, ha1_val] at hlt
          have hja : (K'.1.orderEmbOfFin K'.2 j).1 ≠ a.1 := fun h => hnj (Fin.ext h)
          exact Fin.lt_def.mpr (by omega)
        · rw [Equiv.swap_apply_of_ne_of_ne hni hi1]
          by_cases hj1 : K'.1.orderEmbOfFin K'.2 j = a1
          · rw [hj1, Equiv.swap_apply_right]; rw [hj1, ha1_val] at hlt
            exact Fin.lt_def.mpr (by omega)
          · rw [Equiv.swap_apply_of_ne_of_ne hnj hj1]; exact hlt
      have hmem : ∀ i : Fin p, Equiv.swap a a1 (K'.1.orderEmbOfFin K'.2 i) ∈ K.1 := fun i =>
        (hswap_K _).mpr (Finset.orderEmbOfFin_mem K'.1 K'.2 i)
      have hu := Finset.orderEmbOfFin_unique K.2 hmem hsm
      intro i; exact congrFun hu i
    have hswap_ordKc : ∀ i : Fin (p + 1),
        Equiv.swap a a1 ((complSubFin K').1.orderEmbOfFin (complSubFin K').2 i) =
          (complSubFin K).1.orderEmbOfFin (complSubFin K).2 i := by
      have hsm : StrictMono (fun i : Fin (p + 1) => Equiv.swap a a1 ((complSubFin K').1.orderEmbOfFin (complSubFin K').2 i)) := by
        intro i j hij; dsimp only
        have hlt : ((complSubFin K').1.orderEmbOfFin (complSubFin K').2 i).1 <
            ((complSubFin K').1.orderEmbOfFin (complSubFin K').2 j).1 :=
          ((complSubFin K').1.orderEmbOfFin (complSubFin K').2).strictMono hij
        have hni : (complSubFin K').1.orderEmbOfFin (complSubFin K').2 i ≠ a1 := fun h => by
          have hm := Finset.orderEmbOfFin_mem (complSubFin K').1 (complSubFin K').2 i
          rw [h] at hm; exact Finset.mem_compl.mp hm (Finset.mem_insert_self a1 _)
        have hnj : (complSubFin K').1.orderEmbOfFin (complSubFin K').2 j ≠ a1 := fun h => by
          have hm := Finset.orderEmbOfFin_mem (complSubFin K').1 (complSubFin K').2 j
          rw [h] at hm; exact Finset.mem_compl.mp hm (Finset.mem_insert_self a1 _)
        have ha1_val : a1.1 = a.1 - 1 := rfl
        by_cases hia : (complSubFin K').1.orderEmbOfFin (complSubFin K').2 i = a
        · rw [hia, Equiv.swap_apply_left]
          have hja : (complSubFin K').1.orderEmbOfFin (complSubFin K').2 j ≠ a := fun h => by rw [hia, h] at hlt; omega
          rw [Equiv.swap_apply_of_ne_of_ne hja hnj]; rw [hia] at hlt
          exact Fin.lt_def.mpr (by rw [ha1_val]; omega)
        · rw [Equiv.swap_apply_of_ne_of_ne hia hni]
          by_cases hja : (complSubFin K').1.orderEmbOfFin (complSubFin K').2 j = a
          · rw [hja, Equiv.swap_apply_left]; rw [hja] at hlt
            have hia1 : ((complSubFin K').1.orderEmbOfFin (complSubFin K').2 i).1 ≠ a1.1 := fun h => hni (Fin.ext h)
            exact Fin.lt_def.mpr (by rw [ha1_val] at hia1 ⊢; omega)
          · rw [Equiv.swap_apply_of_ne_of_ne hja hnj]; exact hlt
      have hmem : ∀ i : Fin (p + 1), Equiv.swap a a1 ((complSubFin K').1.orderEmbOfFin (complSubFin K').2 i) ∈ (complSubFin K).1 := fun i => by
        simp only [complSubFin, Finset.mem_compl, hswap_K]
        exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem (complSubFin K').1 (complSubFin K').2 i)
      have hu := Finset.orderEmbOfFin_unique (complSubFin K).2 hmem hsm
      intro i; exact congrFun hu i
    have hperm_eq : splitPerm p K = Equiv.swap a a1 * splitPerm p K' := by
      ext j; simp only [Equiv.Perm.mul_apply, splitPerm, Equiv.ofBijective_apply]
      by_cases hj : j.1 < p
      · rw [dif_pos hj, dif_pos hj, hswap_ordK]
      · rw [dif_neg hj, dif_neg hj, hswap_ordKc]
    rw [hperm_eq, map_mul, Equiv.Perm.sign_swap ha_ne, Units.val_mul, Int.cast_mul, ih K' hK'_deg]
    simp [pow_succ, mul_comm]

/-- Determinant of a `(2p + 1) × (2p + 1)` matrix whose first `p` columns are standard basis
vectors `e_{K_0}, ..., e_{K_{p-1}}` and last `p + 1` columns are `G`. -/
private lemma det_block_std_cols {R : Type*} [CommRing R] (p : ℕ) (K : SubFin (2 * p + 1) p)
    (G : Fin (2 * p + 1) → Fin (p + 1) → R) :
    let M : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) R := fun i j =>
      if h : j.1 < p then (if i = K.1.orderEmbOfFin K.2 ⟨j.1, h⟩ then 1 else 0)
      else G i ⟨j.1 - p, by have := j.2; omega⟩
    M.det = (-1 : R) ^ degSubFin K *
      (Matrix.of fun (r c : Fin (p + 1)) =>
        G ((complSubFin K).1.orderEmbOfFin (complSubFin K).2 r) c).det := by
  intro M
  let σ := splitPerm p K
  have hperm := Matrix.det_permute σ M
  -- `M.submatrix σ id` is block upper-triangular with top-left block `1` and bottom-right block `G_sub`!
  let eSum : Fin p ⊕ Fin (p + 1) ≃ Fin (2 * p + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let M' : Matrix (Fin p ⊕ Fin (p + 1)) (Fin p ⊕ Fin (p + 1)) R :=
    (M.submatrix σ id).submatrix eSum eSum
  have hM'_det : M'.det = (M.submatrix σ id).det := Matrix.det_reindex_self eSum.symm (M.submatrix σ id)
  have hblocks : M' = Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R)
      (fun (r : Fin p) (c : Fin (p + 1)) => G (K.1.orderEmbOfFin K.2 r) c)
      (0 : Matrix (Fin (p + 1)) (Fin p) R)
      (Matrix.of fun (r c : Fin (p + 1)) => G ((complSubFin K).1.orderEmbOfFin (complSubFin K).2 r) c) := by
    ext x y
    rcases x with r | r <;> rcases y with c | c
    · simp only [M', Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁, Matrix.one_apply,
        M, σ, splitPerm, Equiv.ofBijective_apply, eSum, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finCongr_apply, Fin.val_cast, Fin.val_castAdd, r.2, c.2, ↓reduceDIte,
        (K.1.orderEmbOfFin K.2).injective.eq_iff, Fin.eta]
    · simp only [M', Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₂,
        M, σ, splitPerm, Equiv.ofBijective_apply, eSum, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
        r.2, ↓reduceDIte, show ¬ p + c.1 < p by omega, show p + c.1 - p = c.1 by omega, Fin.eta]
    · simp only [M', Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        M, σ, splitPerm, Equiv.ofBijective_apply, eSum, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
        c.2, ↓reduceDIte, show ¬ p + r.1 < p by omega]
      rw [if_neg]
      intro heq
      have h1 := Finset.orderEmbOfFin_mem (complSubFin K).1 (complSubFin K).2 ⟨p + r.1 - p, by have := r.2; omega⟩
      have h2 := Finset.orderEmbOfFin_mem K.1 K.2 ⟨c.1, c.2⟩
      exact Finset.mem_compl.mp h1 (heq ▸ h2)
    · simp only [M', Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        M, σ, splitPerm, Equiv.ofBijective_apply, eSum, Equiv.trans_apply,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
        show ¬ p + r.1 < p by omega, show ¬ p + c.1 < p by omega,
        show p + r.1 - p = r.1 by omega, show p + c.1 - p = c.1 by omega, ↓reduceDIte, Fin.eta]
  have hdet_sub : (M.submatrix σ id).det =
      (Matrix.of fun (r c : Fin (p + 1)) =>
        G ((complSubFin K).1.orderEmbOfFin (complSubFin K).2 r) c).det := by
    rw [← hM'_det, hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  rw [hperm, sign_splitPerm] at hdet_sub
  have hsq : (-1 : R) ^ degSubFin K * (-1 : R) ^ degSubFin K = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc M.det = ((-1 : R) ^ degSubFin K * (-1 : R) ^ degSubFin K) * M.det := by rw [hsq, one_mul]
    _ = (-1 : R) ^ degSubFin K * ((-1 : R) ^ degSubFin K * M.det) := by ring
    _ = _ := by rw [hdet_sub]

/-- Every `p × p` minor of the bidiagonal matrix `matPhi p` on strictly increasing row/column
subsets equals its single diagonal product! -/
private lemma matPhi_minor_eq_diag (p : ℕ) (R L : SubFin (2 * p + 1) p) :
    (Matrix.of fun (i j : Fin p) =>
      matPhi p (R.1.orderEmbOfFin R.2 i) (L.1.orderEmbOfFin L.2 j)).det =
    ∏ j : Fin p, matPhi p (R.1.orderEmbOfFin R.2 j) (L.1.orderEmbOfFin L.2 j) := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin p))]
  · simp
  · intro τ _ hne
    -- If `τ ≠ 1`, find the least `j` with `τ j ≠ j`; then `τ j > j`, and `k := τ⁻¹ j > j`,
    -- giving `R_{τ j} > R_j = R_{τ k}` while `matPhi (R_{τ k}) (L_k) ≠ 0` forces `R_j ≥ L_k ≥ L_j + 1`,
    -- so `R_{τ j} > L_j + 1`, forcing `matPhi (R_{τ j}) (L_j) = 0`!
    have hex : ∃ j : Fin p, τ j ≠ j := by
      by_contra hall; push_neg at hall; exact hne (Equiv.ext hall)
    let S := Finset.univ.filter fun j : Fin p => τ j ≠ j
    have hSne : S.Nonempty := by obtain ⟨j, hj⟩ := hex; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let j0 := S.min' hSne
    have hj0_ne : τ j0 ≠ j0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hlt_fix : ∀ i : Fin p, i < j0 → τ i = i := fun i hi => by
      by_contra hne'
      have := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
      exact not_lt_of_ge this hi
    have hj0_lt : j0 < τ j0 := by
      by_contra hle; push_neg at hle
      have hlt : τ j0 < j0 := lt_of_le_of_ne hle hj0_ne
      exact hj0_ne (τ.injective (hlt_fix (τ j0) hlt).symm).symm
    let k0 := τ.symm j0
    have hk0_gt : j0 < k0 := by
      by_contra hle; push_neg at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact hj0_ne (by simpa [k0] using congrArg τ heq.symm)
      · exact (ne_of_lt hlt) ((hlt_fix k0 hlt).symm.trans (τ.apply_symm_apply j0))
    -- Either `matPhi (R_{τ j0}) (L_{j0}) = 0` or `matPhi (R_{τ k0}) (L_{k0}) = 0`!
    have hprod0 : ∏ j : Fin p, matPhi p (R.1.orderEmbOfFin R.2 (τ j)) (L.1.orderEmbOfFin L.2 j) = 0 := by
      by_cases h1 : matPhi p (R.1.orderEmbOfFin R.2 (τ k0)) (L.1.orderEmbOfFin L.2 k0) = 0
      · exact Finset.prod_eq_zero (Finset.mem_univ k0) h1
      · refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
        have hR_ge : (L.1.orderEmbOfFin L.2 k0).1 ≤ (R.1.orderEmbOfFin R.2 j0).1 := by
          have hk0_eq : τ k0 = j0 := τ.apply_symm_apply j0
          rw [hk0_eq] at h1
          simp only [matPhi] at h1
          split_ifs at h1 with ha hb
          · rw [ha]
          · omega
          · exact absurd rfl h1
        have hL_lt : (L.1.orderEmbOfFin L.2 j0).1 < (L.1.orderEmbOfFin L.2 k0).1 :=
          (L.1.orderEmbOfFin L.2).strictMono hk0_gt
        have hR_lt : (R.1.orderEmbOfFin R.2 j0).1 < (R.1.orderEmbOfFin R.2 (τ j0)).1 :=
          (R.1.orderEmbOfFin R.2).strictMono hj0_lt
        simp only [matPhi]
        rw [if_neg (fun h => by have := congrArg Fin.val h; omega), if_neg (by omega)]
    simp only [Matrix.of_apply]; rw [hprod0, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix-determinant identity for `T̃_{p, t^{2p + 1}}`:
`(T̃_{p, t^{2p+1}}(e_L))_M = [u^{p - 1}] det(matT_sub p L M)` for every `p ≥ 1`. -/
lemma TtildeMod_eq_det_coeff {p : ℕ} (hp : 1 ≤ p)
    (L : SubFin (2 * p + 1) p) (M : SubFin (2 * p + 1) (p + 1)) :
    TtildeMod (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p (Pi.single L 1) M =
      (matT_sub p L M).det.coeff (p - 1) := by
  -- Expand `(matT_sub p L M).det` along column 0 and apply `matPhi_minor_eq_diag`!
  rw [Matrix.det_succ_column_zero, Polynomial.finset_sum_coeff]
  -- Simplify LHS to `TtildeBasis p (map val L) (map val M)`!
  have hlhs : TtildeMod (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p (Pi.single L 1) M =
      TtildeBasis (R := ℂ) p ⟨L.1.map Fin.valEmbedding, by rw [Finset.card_map, L.2]⟩
        ⟨M.1.map Fin.valEmbedding, by rw [Finset.card_map, M.2]⟩ := by
    simp only [TtildeMod, LinearMap.comp_apply]
    have hlift : extLift (2 * p + 1) p (Pi.single L 1) =
        Finsupp.single ⟨L.1.map Fin.valEmbedding, by rw [Finset.card_map, L.2]⟩ 1 := by
      simp only [extLift, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single L]
      · simp [subFinToSubNat]
      · intro K _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ L) h
    rw [hlift, TtildeR_single, one_smul]
    set ω := TtildeBasis (R := ℂ) p ⟨L.1.map Fin.valEmbedding, by rw [Finset.card_map, L.2]⟩
    conv_lhs => rw [← Finsupp.sum_single ω, Finsupp.sum, map_sum]
    rw [Finset.sum_apply]
    let SM : SubNat (p + 1) := ⟨M.1.map Fin.valEmbedding, by rw [Finset.card_map, M.2]⟩
    by_cases hSM : SM ∈ ω.support
    · rw [Finset.sum_eq_single SM]
      · rw [show Finsupp.single SM (ω SM) = ω SM • Finsupp.single SM 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
          map_smul, Pi.smul_apply, smul_eq_mul, extProj_X_pow_single, if_pos rfl, mul_one]
      · intro S _ hne
        rw [show Finsupp.single S (ω S) = ω S • Finsupp.single S 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
          map_smul, Pi.smul_apply, smul_eq_mul, extProj_X_pow_single, if_neg (fun h => hne (Subtype.ext h.symm)), mul_zero]
      · intro h; exact absurd hSM h
    · rw [Finsupp.notMem_support_iff.mp hSM]
      refine Finset.sum_eq_zero fun S hS => ?_
      have hne : S ≠ SM := fun h => hSM (h ▸ hS)
      rw [show Finsupp.single S (ω S) = ω S • Finsupp.single S 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
        map_smul, Pi.smul_apply, smul_eq_mul, extProj_X_pow_single, if_neg (fun h => hne (Subtype.ext h.symm)), mul_zero]
  rw [hlhs]
  -- Now compare the RHS sum over `i : Fin (p + 1)` with `TtildeBasis` sum over `A ⊆ L`, `|A| < p`!
  let SL : SubNat p := ⟨L.1.map Fin.valEmbedding, by rw [Finset.card_map, L.2]⟩
  let SM : SubNat (p + 1) := ⟨M.1.map Fin.valEmbedding, by rw [Finset.card_map, M.2]⟩
  -- For each `i : Fin (p + 1)`, the submatrix `(matT_sub p L M).submatrix i.succAbove Fin.succ` equals the bidiagonal minor
  -- on `R_i := M \ {m_i}` and `L`!
  have hrhs_term : ∀ i : Fin (p + 1),
      let mi := M.1.orderEmbOfFin M.2 i
      let Ri : SubFin (2 * p + 1) p := ⟨M.1.erase mi, by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem M.1 M.2 i), M.2]; omega⟩
      ((-1 : ℂ[X]) ^ i.1 * matT_sub p L M i 0 * ((matT_sub p L M).submatrix i.succAbove Fin.succ).det).coeff (p - 1) =
        if (∀ j : Fin p, (Ri.1.orderEmbOfFin Ri.2 j).1 = (L.1.orderEmbOfFin L.2 j).1 ∨
            (Ri.1.orderEmbOfFin Ri.2 j).1 = (L.1.orderEmbOfFin L.2 j).1 + 1) ∧
          mi.1 + (Finset.univ.filter fun j : Fin p => (Ri.1.orderEmbOfFin Ri.2 j).1 = (L.1.orderEmbOfFin L.2 j).1 + 1).card = p - 1
        then (-1 : ℂ) ^ i.1 * ((mi.1 + 1 : ℕ) : ℂ) *
          (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin p => (Ri.1.orderEmbOfFin Ri.2 j).1 = (L.1.orderEmbOfFin L.2 j).1 + 1).card
        else 0 := by
    intro i mi Ri
    have hord_Ri : ∀ j : Fin p, Ri.1.orderEmbOfFin Ri.2 j = M.1.orderEmbOfFin M.2 (i.succAbove j) := by
      have hsm : StrictMono (fun j : Fin p => M.1.orderEmbOfFin M.2 (i.succAbove j)) :=
        (M.1.orderEmbOfFin M.2).strictMono.comp (Fin.strictMono_succAbove i)
      have hmem : ∀ j : Fin p, M.1.orderEmbOfFin M.2 (i.succAbove j) ∈ Ri.1 := fun j =>
        Finset.mem_erase.mpr ⟨(M.1.orderEmbOfFin M.2).injective.ne (Fin.succAbove_ne i j),
          Finset.orderEmbOfFin_mem M.1 M.2 _⟩
      have hu := Finset.orderEmbOfFin_unique Ri.2 hmem hsm
      intro j; exact (congrFun hu j).symm
    have hsub : (matT_sub p L M).submatrix i.succAbove Fin.succ =
        Matrix.of fun (r c : Fin p) => matPhi p (Ri.1.orderEmbOfFin Ri.2 r) (L.1.orderEmbOfFin L.2 c) := by
      ext r c; simp only [Matrix.submatrix_apply, Matrix.of_apply, matT_sub, Fin.cases_succ, hord_Ri]
    rw [hsub, matPhi_minor_eq_diag]
    have hcol0 : matT_sub p L M i 0 = vecV2 p mi := by simp [matT_sub, mi]
    rw [hcol0, vecV2]
    let B := Finset.univ.filter fun j : Fin p => (Ri.1.orderEmbOfFin Ri.2 j).1 = (L.1.orderEmbOfFin L.2 j).1 + 1
    by_cases hall : ∀ j : Fin p, (Ri.1.orderEmbOfFin Ri.2 j).1 = (L.1.orderEmbOfFin L.2 j).1 ∨
        (Ri.1.orderEmbOfFin Ri.2 j).1 = (L.1.orderEmbOfFin L.2 j).1 + 1
    · have hprod : ∏ j : Fin p, matPhi p (Ri.1.orderEmbOfFin Ri.2 j) (L.1.orderEmbOfFin L.2 j) =
          Polynomial.C ((-1 : ℂ) ^ B.card) * Polynomial.X ^ B.card := by
        have h1 : ∀ j : Fin p, matPhi p (Ri.1.orderEmbOfFin Ri.2 j) (L.1.orderEmbOfFin L.2 j) =
            if j ∈ B then -Polynomial.X else 1 := fun j => by
          rcases hall j with heq | hsucc
          · have hne : j ∉ B := by simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rw [if_neg hne]; simp [matPhi, Fin.ext heq]
          · have hmem : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsucc⟩
            rw [if_pos hmem]; simp [matPhi, show Ri.1.orderEmbOfFin Ri.2 j ≠ L.1.orderEmbOfFin L.2 j from fun h => by
              have := congrArg Fin.val h; omega, hsucc]
        simp_rw [h1]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
          show (-Polynomial.X : ℂ[X]) = Polynomial.C (-1 : ℂ) * Polynomial.X by simp,
          mul_pow, ← map_pow]
        simp
      rw [hprod]
      have hpoly : (-1 : ℂ[X]) ^ i.1 * (((mi.1 + 1 : ℕ) : ℂ[X]) * Polynomial.X ^ mi.1) *
            (Polynomial.C ((-1 : ℂ) ^ B.card) * Polynomial.X ^ B.card) =
          Polynomial.C ((-1 : ℂ) ^ i.1 * ((mi.1 + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ B.card) * Polynomial.X ^ (mi.1 + B.card) := by
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast, pow_add]; ring
      rw [hpoly, Polynomial.coeff_C_mul_X_pow]
      by_cases hdeg : mi.1 + B.card = p - 1
      · rw [if_pos hdeg.symm, if_pos ⟨hall, hdeg⟩]
      · rw [if_neg (Ne.symm hdeg), if_neg (fun h => hdeg h.2)]
    · rw [if_neg (fun h => hall h.1)]
      push_neg at hall
      obtain ⟨j, hj1, hj2⟩ := hall
      have h0 : matPhi p (Ri.1.orderEmbOfFin Ri.2 j) (L.1.orderEmbOfFin L.2 j) = 0 := by
        simp only [matPhi]
        rw [if_neg (fun h => hj1 (congrArg Fin.val h)), if_neg hj2]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero, Polynomial.coeff_zero]
  simp_rw [hrhs_term]
  -- Now evaluate LHS `TtildeBasis p SL SM` and match the unique nonzero term(s) bijectively with RHS!
  unfold TtildeBasis
  rw [if_neg (by omega : p ≠ 0), Finsupp.finset_sum_apply]
  -- On BOTH sides, each nonzero term corresponds to a unique pair `(i, A)` where `mi = p - 1 - |A|`,
  -- `shiftSubset SL A = some (map val Ri)`, and `A = {L_j | R_i_j = L_j + 1}`!
  -- Notice the RHS sum is over `i : Fin (p + 1)` where `mi.1 + |B_i| = p - 1`, and for each such `i`,
  -- `A_i = (B_i.image (L.orderEmbOfFin)).map val` is the UNIQUE `A ⊆ SL` with `|A| < p` giving `SM`!
  let validI := Finset.univ.filter fun i : Fin (p + 1) =>
    let mi := M.1.orderEmbOfFin M.2 i
    let Ri : SubFin (2 * p + 1) p := ⟨M.1.erase mi, by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem M.1 M.2 i), M.2]; omega⟩
    (∀ j : Fin p, (Ri.1.orderEmbOfFin Ri.2 j).1 = (L.1.orderEmbOfFin L.2 j).1 ∨
        (Ri.1.orderEmbOfFin Ri.2 j).1 = (L.1.orderEmbOfFin L.2 j).1 + 1) ∧
      mi.1 + (Finset.univ.filter fun j : Fin p => (Ri.1.orderEmbOfFin Ri.2 j).1 = (L.1.orderEmbOfFin L.2 j).1 + 1).card = p - 1
  let validA := (SL.1.powerset.filter fun A => A.card < p).filter fun A =>
    (match shiftSubset SL A with
      | none => (0 : ExtPoly (p + 1))
      | some S' => ((-1 : ℂ) ^ A.card * ((p - A.card : ℕ) : ℂ)) • wedgeMonoBasis (p - 1 - A.card) S') SM ≠ 0
  rw [← Finset.sum_subset (Finset.subset_univ validI),
      ← Finset.sum_subset (show validA ⊆ SL.1.powerset.filter (fun A => A.card < p) from Finset.filter_subset _ _)]
  · -- Bijection between `validA` and `validI`: `A ↦ unique i with M_i = p - 1 - |A|`!
    have hA_info : ∀ A ∈ validA,
        ∃ (i : Fin (p + 1)), i ∈ validI ∧ (M.1.orderEmbOfFin M.2 i).1 = p - 1 - A.card ∧
          A = (Finset.univ.filter fun j : Fin p =>
            ((⟨M.1.erase (M.1.orderEmbOfFin M.2 i), by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem M.1 M.2 i), M.2]; omega⟩ : SubFin (2 * p + 1) p).1.orderEmbOfFin
              (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem M.1 M.2 i), M.2]; omega) j).1 =
              (L.1.orderEmbOfFin L.2 j).1 + 1).image (fun j => (L.1.orderEmbOfFin L.2 j).1) := by
      intro A hA
      have hA_mem := (Finset.mem_filter.mp hA).1
      have hA_nz := (Finset.mem_filter.mp hA).2
      have hA_sub : A ⊆ SL.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hA_mem).1
      have hA_lt : A.card < p := (Finset.mem_filter.mp hA_mem).2
      unfold shiftSubset at hA_nz; dsimp only at hA_nz
      split_ifs at hA_nz with hcard
      · let S' : SubNat p := ⟨SL.1.image (fun x => if x ∈ A then x + 1 else x), hcard⟩
        dsimp only at hA_nz
        unfold wedgeMonoBasis at hA_nz
        by_cases hnot : p - 1 - A.card ∉ S'.1
        · rw [dif_pos hnot] at hA_nz
          have hSM_eq : SM = ⟨insert (p - 1 - A.card) S'.1, by rw [Finset.card_insert_of_notMem hnot, S'.2]⟩ := by
            by_contra hne
            dsimp only [S'] at hne
            exact hA_nz (by rw [Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero, smul_zero])
          have hm_mem : (⟨p - 1 - A.card, by omega⟩ : Fin (2 * p + 1)) ∈ M.1 := by
            have h1 : p - 1 - A.card ∈ SM.1 := by rw [hSM_eq]; exact Finset.mem_insert_self _ _
            obtain ⟨u, huM, huval⟩ := Finset.mem_map.mp h1
            convert huM using 1; exact Fin.ext huval.symm
          have hm_rng : (⟨p - 1 - A.card, by omega⟩ : Fin (2 * p + 1)) ∈ Set.range (M.1.orderEmbOfFin M.2) := by
            rw [Finset.range_orderEmbOfFin]; exact hm_mem
          obtain ⟨i, hi_eq⟩ := hm_rng
          let mi := M.1.orderEmbOfFin M.2 i
          let Ri : SubFin (2 * p + 1) p := ⟨M.1.erase mi, by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem M.1 M.2 i), M.2]; omega⟩
          have hRi_map : Ri.1.map Fin.valEmbedding = S'.1 := by
            have h1 : SM.1.erase (p - 1 - A.card) = S'.1 := by
              rw [hSM_eq]; exact Finset.erase_insert hnot
            rw [← h1]; ext u; simp only [Ri, SM, Finset.mem_map, Finset.mem_erase, Fin.valEmbedding_apply]
            constructor
            · rintro ⟨x, ⟨hne, hxM⟩, rfl⟩
              exact ⟨fun h => hne (Fin.ext (h.trans (congrArg Fin.val hi_eq).symm)), ⟨x, hxM, rfl⟩⟩
            · rintro ⟨hne, ⟨x, hxM, rfl⟩⟩
              exact ⟨x, ⟨fun h => hne (by rw [h]; exact congrArg Fin.val hi_eq), hxM⟩, rfl⟩
          -- `f(j) = L_j + 1_{L_j ∈ A}` is strictly increasing and maps `Fin p` onto `Ri`!
          let f : Fin p → Fin (2 * p + 1) := fun j =>
            ⟨(L.1.orderEmbOfFin L.2 j).1 + if (L.1.orderEmbOfFin L.2 j).1 ∈ A then 1 else 0, by
              have hmemS' : (L.1.orderEmbOfFin L.2 j).1 + (if (L.1.orderEmbOfFin L.2 j).1 ∈ A then 1 else 0) ∈ S'.1 := by
                refine Finset.mem_image.mpr ⟨(L.1.orderEmbOfFin L.2 j).1,
                  Finset.mem_map.mpr ⟨L.1.orderEmbOfFin L.2 j, Finset.orderEmbOfFin_mem L.1 L.2 j, rfl⟩, by split_ifs <;> rfl⟩
              rw [← hRi_map] at hmemS'; obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hmemS'; rw [← hu]; exact u.2⟩
          have hf_mem : ∀ j : Fin p, f j ∈ Ri.1 := fun j => by
            have h1 : (f j).1 ∈ Ri.1.map Fin.valEmbedding := by
              rw [hRi_map]; exact Finset.mem_image.mpr ⟨(L.1.orderEmbOfFin L.2 j).1,
                Finset.mem_map.mpr ⟨L.1.orderEmbOfFin L.2 j, Finset.orderEmbOfFin_mem L.1 L.2 j, rfl⟩, by dsimp [f]; split_ifs <;> rfl⟩
            obtain ⟨u, hu, huval⟩ := Finset.mem_map.mp h1; exact (Fin.ext huval) ▸ hu
          have hf_img : Finset.univ.image f = Ri.1 := by
            have hval : (Finset.univ.image f).map Fin.valEmbedding = Ri.1.map Fin.valEmbedding := by
              rw [hRi_map]; ext u
              simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and, Fin.valEmbedding_apply, S', SL]
              constructor
              · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
                exact ⟨(L.1.orderEmbOfFin L.2 j).1, ⟨L.1.orderEmbOfFin L.2 j, Finset.orderEmbOfFin_mem L.1 L.2 j, rfl⟩, by dsimp [f]; split_ifs <;> rfl⟩
              · rintro ⟨_, ⟨x, hxL, rfl⟩, rfl⟩
                have hm : x ∈ Set.range (L.1.orderEmbOfFin L.2) := by rw [Finset.range_orderEmbOfFin]; exact hxL
                obtain ⟨j, rfl⟩ := hm; exact ⟨f j, ⟨j, rfl⟩, by dsimp [f]; split_ifs <;> rfl⟩
            ext x; have h := Finset.ext_iff.mp hval x.1
            simp only [Finset.mem_map, Fin.valEmbedding_apply] at h
            constructor
            · intro hx; obtain ⟨y, hy, hxy⟩ := h.mp ⟨x, hx, rfl⟩; exact Fin.ext hxy ▸ hy
            · intro hx; obtain ⟨y, hy, hxy⟩ := h.mpr ⟨x, hx, rfl⟩; exact Fin.ext hxy ▸ hy
          have hf_mono : Monotone f := fun a b hab => by
            rcases eq_or_lt_of_le hab with rfl | hlt
            · exact le_rfl
            · have := (L.1.orderEmbOfFin L.2).strictMono hlt
              exact Fin.mk_le_mk.mpr (by split_ifs <;> omega)
          have hf_inj : Function.Injective f := by
            have hc : (Finset.univ.image f).card = (Finset.univ : Finset (Fin p)).card := by
              rw [hf_img, Ri.2, Finset.card_univ, Fintype.card_fin]
            exact fun a b hab => Finset.injOn_of_card_image_eq hc (Finset.mem_univ a) (Finset.mem_univ b) hab
          have hord_eq : ∀ j : Fin p, Ri.1.orderEmbOfFin Ri.2 j = f j := fun j =>
            (congrFun (Finset.orderEmbOfFin_unique Ri.2 hf_mem (hf_mono.strictMono_of_injective hf_inj)) j).symm
          have hB_eq : (Finset.univ.filter fun j : Fin p => (Ri.1.orderEmbOfFin Ri.2 j).1 = (L.1.orderEmbOfFin L.2 j).1 + 1) =
              Finset.univ.filter fun j : Fin p => (L.1.orderEmbOfFin L.2 j).1 ∈ A := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hord_eq, f]
            by_cases hmem : (L.1.orderEmbOfFin L.2 j).1 ∈ A <;> simp [hmem]
          have hA_eq : A = (Finset.univ.filter fun j : Fin p => (L.1.orderEmbOfFin L.2 j).1 ∈ A).image
              (fun j => (L.1.orderEmbOfFin L.2 j).1) := by
            ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hu
              obtain ⟨x, hxL, rfl⟩ := Finset.mem_map.mp (hA_sub hu)
              have hm : x ∈ Set.range (L.1.orderEmbOfFin L.2) := by rw [Finset.range_orderEmbOfFin]; exact hxL
              obtain ⟨j, rfl⟩ := hm; exact ⟨j, hu, rfl⟩
            · rintro ⟨j, hj, rfl⟩; exact hj
          have hB_card : (Finset.univ.filter fun j : Fin p => (Ri.1.orderEmbOfFin Ri.2 j).1 = (L.1.orderEmbOfFin L.2 j).1 + 1).card = A.card := by
            rw [hB_eq]; conv_rhs => rw [hA_eq]
            rw [Finset.card_image_of_injective _ (fun _ _ h => (L.1.orderEmbOfFin L.2).injective (Fin.ext h))]
          have hmi_v : (M.1.orderEmbOfFin M.2 i).1 = p - 1 - A.card := congrArg Fin.val hi_eq
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun j => by rw [hord_eq]; dsimp [f]; split_ifs <;> simp, by rw [hB_card, hmi_v]; omega⟩⟩,
            hmi_v, by rw [hB_eq]; exact hA_eq⟩
        · rw [dif_neg hnot] at hA_nz; simp at hA_nz
      · exact absurd rfl hA_nz
    refine Finset.sum_bij (fun A hA => (hA_info A hA).choose)
      (fun A hA => (hA_info A hA).choose_spec.1)
      (fun A₁ hA₁ A₂ hA₂ heq => by
        dsimp only at heq
        have h1 := (hA_info A₁ hA₁).choose_spec.2.2
        have h2 := (hA_info A₂ hA₂).choose_spec.2.2
        rw [h1, h2, heq])
      (fun i hi => ?_)
      (fun A hA => ?_)
    · -- Surjectivity: given `i ∈ validI`, build `A` from `B_i`!
      have ⟨hall, hdeg⟩ := (Finset.mem_filter.mp hi).2
      let mi := M.1.orderEmbOfFin M.2 i
      let Ri : SubFin (2 * p + 1) p := ⟨M.1.erase mi, by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem M.1 M.2 i), M.2]; omega⟩
      let B := Finset.univ.filter fun j : Fin p => (Ri.1.orderEmbOfFin Ri.2 j).1 = (L.1.orderEmbOfFin L.2 j).1 + 1
      change mi.1 + B.card = p - 1 at hdeg
      let A : Finset ℕ := B.image fun j => (L.1.orderEmbOfFin L.2 j).1
      have hA_card : A.card = B.card :=
        Finset.card_image_of_injective _ (fun _ _ h => (L.1.orderEmbOfFin L.2).injective (Fin.ext h))
      have hA_sub : A ⊆ SL.1 := fun u hu => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_map.mpr ⟨L.1.orderEmbOfFin L.2 j, Finset.orderEmbOfFin_mem L.1 L.2 j, rfl⟩
      have hA_lt : A.card < p := by omega
      have hS'_eq : SL.1.image (fun x => if x ∈ A then x + 1 else x) = Ri.1.map Fin.valEmbedding := by
        ext u; simp only [Finset.mem_image, Finset.mem_map, SL, Fin.valEmbedding_apply]
        constructor
        · rintro ⟨_, ⟨x, hxL, rfl⟩, rfl⟩
          have hm : x ∈ Set.range (L.1.orderEmbOfFin L.2) := by rw [Finset.range_orderEmbOfFin]; exact hxL
          obtain ⟨j, rfl⟩ := hm
          refine ⟨Ri.1.orderEmbOfFin Ri.2 j, Finset.orderEmbOfFin_mem Ri.1 Ri.2 j, ?_⟩
          by_cases hjB : j ∈ B
          · have hmemA : (L.1.orderEmbOfFin L.2 j).1 ∈ A := Finset.mem_image_of_mem _ hjB
            rw [if_pos hmemA]; exact (Finset.mem_filter.mp hjB).2
          · have hnotA : (L.1.orderEmbOfFin L.2 j).1 ∉ A := by
              rintro hmem; obtain ⟨k, hkB, hkEq⟩ := Finset.mem_image.mp hmem
              exact hjB ((L.1.orderEmbOfFin L.2).injective (Fin.ext hkEq) ▸ hkB)
            rw [if_neg hnotA]
            rcases hall j with h0 | h1
            · exact h0
            · exact absurd (show j ∈ B from Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩) hjB
        · rintro ⟨y, hyRi, rfl⟩
          have hm : y ∈ Set.range (Ri.1.orderEmbOfFin Ri.2) := by rw [Finset.range_orderEmbOfFin]; exact hyRi
          obtain ⟨j, rfl⟩ := hm
          refine ⟨(L.1.orderEmbOfFin L.2 j).1, ⟨L.1.orderEmbOfFin L.2 j, Finset.orderEmbOfFin_mem L.1 L.2 j, rfl⟩, ?_⟩
          by_cases hjB : j ∈ B
          · rw [if_pos (Finset.mem_image_of_mem _ hjB)]; exact (Finset.mem_filter.mp hjB).2.symm
          · have hnotA : (L.1.orderEmbOfFin L.2 j).1 ∉ A := by
              rintro hmem; obtain ⟨k, hkB, hkEq⟩ := Finset.mem_image.mp hmem
              exact hjB ((L.1.orderEmbOfFin L.2).injective (Fin.ext hkEq) ▸ hkB)
            rw [if_neg hnotA]
            rcases hall j with h0 | h1
            · exact h0.symm
            · exact absurd (show j ∈ B from Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩) hjB
      have hA_val : A ∈ validA := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_sub, hA_lt⟩, ?_⟩
        have hcard : (SL.1.image (fun x => if x ∈ A then x + 1 else x)).card = p := by
          rw [hS'_eq, Finset.card_map, Ri.2]
        unfold shiftSubset; rw [dif_pos hcard]; dsimp only
        have hmi_eq : p - 1 - A.card = mi.1 := by omega
        have hnot : p - 1 - A.card ∉ (SL.1.image (fun x => if x ∈ A then x + 1 else x)) := by
          rw [hS'_eq, hmi_eq]; simp [Ri]
        unfold wedgeMonoBasis; rw [dif_pos hnot]
        have hSM_eq : (⟨insert (p - 1 - A.card) (SL.1.image (fun x => if x ∈ A then x + 1 else x)), by
            rw [Finset.card_insert_of_notMem hnot, hcard]⟩ : SubNat (p + 1)) = SM := by
          apply Subtype.ext; dsimp only; rw [hS'_eq, hmi_eq]
          ext u; simp only [SM, Ri, Finset.mem_insert, Finset.mem_map, Finset.mem_erase, Fin.valEmbedding_apply]
          constructor
          · rintro (rfl | ⟨x, ⟨_, hxM⟩, rfl⟩)
            · exact ⟨mi, Finset.orderEmbOfFin_mem M.1 M.2 i, rfl⟩
            · exact ⟨x, hxM, rfl⟩
          · rintro ⟨x, hxM, rfl⟩
            by_cases hxm : x = mi
            · exact Or.inl (congrArg Fin.val hxm)
            · exact Or.inr ⟨x, ⟨hxm, hxM⟩, rfl⟩
        rw [hSM_eq, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]
        refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (by omega)))
          (pow_ne_zero _ (by norm_num))
      refine ⟨A, hA_val, ?_⟩
      have h2 := (hA_info A hA_val).choose_spec.2.1
      dsimp only
      exact (M.1.orderEmbOfFin M.2).injective (Fin.ext (by change (M.1.orderEmbOfFin M.2 _).1 = mi.1; omega))
    · -- Term equality for `A ∈ validA`!
      dsimp only
      have hi_val : (hA_info A hA).choose ∈ validI := (hA_info A hA).choose_spec.1
      have hmi_val : (M.1.orderEmbOfFin M.2 (hA_info A hA).choose).1 = p - 1 - A.card := (hA_info A hA).choose_spec.2.1
      have hA_eq := (hA_info A hA).choose_spec.2.2
      generalize (hA_info A hA).choose = i at hi_val hmi_val hA_eq ⊢
      have ⟨hall, hdeg⟩ := (Finset.mem_filter.mp hi_val).2
      rw [if_pos ⟨hall, hdeg⟩]
      let mi := M.1.orderEmbOfFin M.2 i
      let Ri : SubFin (2 * p + 1) p := ⟨M.1.erase mi, by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem M.1 M.2 i), M.2]; omega⟩
      let B := Finset.univ.filter fun j : Fin p => (Ri.1.orderEmbOfFin Ri.2 j).1 = (L.1.orderEmbOfFin L.2 j).1 + 1
      change mi.1 + B.card = p - 1 at hdeg
      have hB_card : B.card = A.card := by
        rw [hA_eq, Finset.card_image_of_injective _ (fun _ _ h => (L.1.orderEmbOfFin L.2).injective (Fin.ext h))]
      have hS'_eq : SL.1.image (fun x => if x ∈ A then x + 1 else x) = Ri.1.map Fin.valEmbedding := by
        ext u; simp only [Finset.mem_image, Finset.mem_map, SL, Fin.valEmbedding_apply]
        constructor
        · rintro ⟨_, ⟨x, hxL, rfl⟩, rfl⟩
          have hm : x ∈ Set.range (L.1.orderEmbOfFin L.2) := by rw [Finset.range_orderEmbOfFin]; exact hxL
          obtain ⟨j, rfl⟩ := hm
          refine ⟨Ri.1.orderEmbOfFin Ri.2 j, Finset.orderEmbOfFin_mem Ri.1 Ri.2 j, ?_⟩
          by_cases hjB : j ∈ B
          · rw [if_pos (by rw [hA_eq]; exact Finset.mem_image_of_mem _ hjB)]; exact (Finset.mem_filter.mp hjB).2
          · have hnotA : (L.1.orderEmbOfFin L.2 j).1 ∉ A := by
              rw [hA_eq]; rintro hmem; obtain ⟨k, hkB, hkEq⟩ := Finset.mem_image.mp hmem
              exact hjB ((L.1.orderEmbOfFin L.2).injective (Fin.ext hkEq) ▸ hkB)
            rw [if_neg hnotA]; rcases hall j with h0 | h1; exact h0
            exact absurd (show j ∈ B from Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩) hjB
        · rintro ⟨y, hyRi, rfl⟩
          have hm : y ∈ Set.range (Ri.1.orderEmbOfFin Ri.2) := by rw [Finset.range_orderEmbOfFin]; exact hyRi
          obtain ⟨j, rfl⟩ := hm
          refine ⟨(L.1.orderEmbOfFin L.2 j).1, ⟨L.1.orderEmbOfFin L.2 j, Finset.orderEmbOfFin_mem L.1 L.2 j, rfl⟩, ?_⟩
          by_cases hjB : j ∈ B
          · rw [if_pos (by rw [hA_eq]; exact Finset.mem_image_of_mem _ hjB)]; exact (Finset.mem_filter.mp hjB).2.symm
          · have hnotA : (L.1.orderEmbOfFin L.2 j).1 ∉ A := by
              rw [hA_eq]; rintro hmem; obtain ⟨k, hkB, hkEq⟩ := Finset.mem_image.mp hmem
              exact hjB ((L.1.orderEmbOfFin L.2).injective (Fin.ext hkEq) ▸ hkB)
            rw [if_neg hnotA]; rcases hall j with h0 | h1; exact h0.symm
            exact absurd (show j ∈ B from Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩) hjB
      have hcard : (SL.1.image (fun x => if x ∈ A then x + 1 else x)).card = p := by
        rw [hS'_eq, Finset.card_map, Ri.2]
      unfold shiftSubset; rw [dif_pos hcard]; dsimp only
      have hnot : p - 1 - A.card ∉ (SL.1.image (fun x => if x ∈ A then x + 1 else x)) := by
        rw [hS'_eq, ← hmi_val]
        rintro hmem
        obtain ⟨u, huRi, huval⟩ := Finset.mem_map.mp hmem
        exact (Finset.mem_erase.mp huRi).1 (Fin.ext huval)
      unfold wedgeMonoBasis; rw [dif_pos hnot]
      have hSM_eq : (⟨insert (p - 1 - A.card) (SL.1.image (fun x => if x ∈ A then x + 1 else x)), by
          rw [Finset.card_insert_of_notMem hnot, hcard]⟩ : SubNat (p + 1)) = SM := by
        apply Subtype.ext; dsimp only; rw [hS'_eq, ← hmi_val]
        ext u; simp only [SM, Ri, Finset.mem_insert, Finset.mem_map, Finset.mem_erase, Fin.valEmbedding_apply]
        constructor
        · rintro (rfl | ⟨x, ⟨_, hxM⟩, rfl⟩)
          · exact ⟨mi, Finset.orderEmbOfFin_mem M.1 M.2 i, rfl⟩
          · exact ⟨x, hxM, rfl⟩
        · rintro ⟨x, hxM, rfl⟩
          by_cases hxm : x = mi
          · exact Or.inl (congrArg Fin.val hxm)
          · exact Or.inr ⟨x, ⟨hxm, hxM⟩, rfl⟩
      have hflt_card : ((SL.1.image (fun x => if x ∈ A then x + 1 else x)).filter (· < p - 1 - A.card)).card = i.1 := by
        rw [hS'_eq, ← hmi_val]
        have h1 : ((Ri.1.map Fin.valEmbedding).filter (· < mi.1)) =
            (Finset.univ.filter fun k : Fin (p + 1) => k < i).image (fun k => (M.1.orderEmbOfFin M.2 k).1) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
            Ri, Finset.mem_erase, Fin.valEmbedding_apply]
          constructor
          · rintro ⟨⟨x, ⟨hne, hxM⟩, rfl⟩, hlt⟩
            have hm : x ∈ Set.range (M.1.orderEmbOfFin M.2) := by rw [Finset.range_orderEmbOfFin]; exact hxM
            obtain ⟨k, rfl⟩ := hm
            refine ⟨k, ?_, rfl⟩
            exact (M.1.orderEmbOfFin M.2).strictMono.lt_iff_lt.mp hlt
          · rintro ⟨k, hlt, rfl⟩
            exact ⟨⟨M.1.orderEmbOfFin M.2 k, ⟨(M.1.orderEmbOfFin M.2).injective.ne (ne_of_lt hlt), Finset.orderEmbOfFin_mem M.1 M.2 k⟩, rfl⟩,
              (M.1.orderEmbOfFin M.2).strictMono hlt⟩
        rw [h1, Finset.card_image_of_injective _ (fun _ _ h => (M.1.orderEmbOfFin M.2).injective (Fin.ext h))]
        have h2 : (Finset.univ.filter fun k : Fin (p + 1) => k < i).card = i.1 := by
          have heq : (Finset.univ.filter fun k : Fin (p + 1) => k < i) =
              (Finset.range i.1).attach.image fun t => ⟨t.1, lt_trans (Finset.mem_range.mp t.2) i.2⟩ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun h => ⟨k.1, h, Fin.ext rfl⟩, fun ⟨t, ht, he⟩ => by rw [← he]; exact ht⟩
          rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
        exact h2
      have hmi_p : mi.1 + 1 = p - A.card := by omega
      change (((-1 : ℂ) ^ A.card * ((p - A.card : ℕ) : ℂ)) •
          ((-1 : ℂ) ^ ((SL.1.image (fun x => if x ∈ A then x + 1 else x)).filter (· < p - 1 - A.card)).card •
            Finsupp.single ⟨insert (p - 1 - A.card) (SL.1.image (fun x => if x ∈ A then x + 1 else x)), _⟩ 1)) SM =
        (-1 : ℂ) ^ i.1 * ((mi.1 + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ B.card
      rw [hSM_eq, hflt_card, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, smul_eq_mul, mul_one, hB_card, hmi_p]
      ring
  · intro A hA hnot
    by_contra hne
    apply hnot
    refine Finset.mem_filter.mpr ⟨hA, ?_⟩
    cases hsh : shiftSubset SL A with
    | none =>
      have hsh' : shiftSubset ⟨L.1.map Fin.valEmbedding, by rw [Finset.card_map, L.2]⟩ A = none := hsh
      rw [hsh'] at hne
      exact absurd (by rw [smul_zero, Finsupp.zero_apply]) hne
    | some S' =>
      have hsh' : shiftSubset ⟨L.1.map Fin.valEmbedding, by rw [Finset.card_map, L.2]⟩ A = some S' := hsh
      rw [hsh'] at hne
      exact hne
  · intro i _ hnot
    rw [if_neg (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]

/-- **Theorem 3.13(3c, Part 1) (Exact wedge-adjoint identity `α ∧ T̃_{p, t^{2p+1}}(β) = β ∧ S_{p, t^{2p+1}}(α)`).** -/
theorem theorem_3_13_part3c_adjoint {p : ℕ} (hp : 1 ≤ p)
    (α β : SubFin (2 * p + 1) p → ℂ) :
    wedgePair p α (TtildeMod (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p β) =
      wedgePair p β (wedgeAdjoint p α) := by
  -- Bilinearity reduces to basis elements `α = Pi.single K 1`, `β = Pi.single L 1`!
  have hbasis : ∀ (K L : SubFin (2 * p + 1) p),
      (-1 : ℂ) ^ degSubFin K * TtildeMod (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p (Pi.single L 1) (complSubFin K) =
      (-1 : ℂ) ^ degSubFin L * ((-1 : ℂ) ^ p * (matS_sub p K (complSubFin L)).det.coeff (p - 1)) := by
    intro K L
    rw [TtildeMod_eq_det_coeff hp L (complSubFin K)]
    -- Build the `(2p + 1) × (2p + 1)` matrix `A_u` with columns `(e_K, vecV2, Φ_u e_L)`!
    let G_T : Fin (2 * p + 1) → Fin (p + 1) → ℂ[X] := fun i c =>
      Fin.cases (vecV2 p i) (fun k => matPhi p i (L.1.orderEmbOfFin L.2 k)) c
    let A_u : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℂ[X] := fun i j =>
      if h : j.1 < p then (if i = K.1.orderEmbOfFin K.2 ⟨j.1, h⟩ then 1 else 0)
      else G_T i ⟨j.1 - p, by have := j.2; omega⟩
    have hdet1 : A_u.det = (-1 : ℂ[X]) ^ degSubFin K * (matT_sub p L (complSubFin K)).det := by
      have := det_block_std_cols p K G_T
      exact this
    -- Multiply on the left by `matPsi p` (determinant `1`)!
    let B_u : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℂ[X] := matPsi p * A_u
    have hdet_eq : A_u.det = B_u.det := by rw [Matrix.det_mul, matPsi_det, one_mul]
    -- Compute the columns of `B_u = matPsi p * A_u`!
    have hBu_col : ∀ (i j : Fin (2 * p + 1)),
        B_u i j =
          if h1 : j.1 < p then matPsi p i (K.1.orderEmbOfFin K.2 ⟨j.1, h1⟩)
          else if j.1 = p then vecV3 p i
          else (if i = L.1.orderEmbOfFin L.2 ⟨j.1 - (p + 1), by have := j.2; omega⟩ then 1 else 0) := by
      intro i j
      simp only [B_u, Matrix.mul_apply]
      by_cases h1 : j.1 < p
      · rw [dif_pos h1]
        have hcol : ∀ r : Fin (2 * p + 1), A_u r j = if r = K.1.orderEmbOfFin K.2 ⟨j.1, h1⟩ then 1 else 0 := fun r => by
          simp [A_u, h1]
        simp_rw [hcol]; rw [Finset.sum_eq_single (K.1.orderEmbOfFin K.2 ⟨j.1, h1⟩)]
        · simp
        · intro r _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg h1]
        by_cases h2 : j.1 = p
        · rw [if_pos h2]
          have hcol : ∀ r : Fin (2 * p + 1), A_u r j = vecV2 p r := fun r => by
            simp only [A_u, dif_neg h1, G_T]
            have h0 : (⟨j.1 - p, by have := j.2; omega⟩ : Fin (p + 1)) = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [h0]; rfl
          simp_rw [hcol]
          exact congrFun (matPsi_mulVec_vecV2 p) i
        · rw [if_neg h2]
          have hcol : ∀ r : Fin (2 * p + 1), A_u r j = matPhi p r (L.1.orderEmbOfFin L.2 ⟨j.1 - (p + 1), by have := j.2; omega⟩) := fun r => by
            simp only [A_u, dif_neg h1, G_T]
            have hsucc : (⟨j.1 - p, by have := j.2; omega⟩ : Fin (p + 1)) = Fin.succ ⟨j.1 - (p + 1), by have := j.2; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hsucc]; rfl
          simp_rw [hcol]
          have hmul := congrFun (congrFun (matPsi_mul_matPhi p) i) (L.1.orderEmbOfFin L.2 ⟨j.1 - (p + 1), by have := j.2; omega⟩)
          simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
    -- Permute the columns of `B_u` by `τ : Equiv.Perm (Fin (2 * p + 1))` placing:
    -- `0..p-1 ↦ p+1..2p` (the `L` standard columns), `p ↦ p` (`vecV3`), `p+1..2p ↦ 0..p-1` (the `matPsi e_K` columns)!
    let τ : Equiv.Perm (Fin (2 * p + 1)) :=
      { toFun := fun j =>
          if h1 : j.1 < p then ⟨j.1 + p + 1, by omega⟩
          else if j.1 = p then ⟨p, by omega⟩
          else ⟨j.1 - (p + 1), by have := j.2; omega⟩
        invFun := fun j =>
          if h1 : j.1 < p then ⟨j.1 + p + 1, by omega⟩
          else if j.1 = p then ⟨p, by omega⟩
          else ⟨j.1 - (p + 1), by have := j.2; omega⟩
        left_inv := fun j => by
          by_cases h1 : j.1 < p
          · simp [h1, show ¬ j.1 + p + 1 < p by omega, show j.1 + p + 1 ≠ p by omega]
          · by_cases h2 : j.1 = p
            · exact Fin.ext (by simp [h2])
            · have h3 : j.1 - (p + 1) < p := by have := j.2; omega
              simp only [h1, h2, ↓reduceDIte, ↓reduceIte, h3]; apply Fin.ext; dsimp only; omega
        right_inv := fun j => by
          by_cases h1 : j.1 < p
          · simp [h1, show ¬ j.1 + p + 1 < p by omega, show j.1 + p + 1 ≠ p by omega]
          · by_cases h2 : j.1 = p
            · exact Fin.ext (by simp [h2])
            · have h3 : j.1 - (p + 1) < p := by have := j.2; omega
              simp only [h1, h2, ↓reduceDIte, ↓reduceIte, h3]; apply Fin.ext; dsimp only; omega }
    -- Notice `τ` is the product of `p` disjoint transpositions `swap j (j + p + 1)` (`j < p`), so `sign τ = (-1)^p`!
    have hτ_sign : ((Equiv.Perm.sign τ : ℤ) : ℂ[X]) = (-1 : ℂ[X]) ^ p := by
      let sw (j : ℕ) (hj : j < p) : Equiv.Perm (Fin (2 * p + 1)) :=
        Equiv.swap ⟨j, by omega⟩ ⟨j + p + 1, by omega⟩
      have hprod_eq : ∀ k (hk : k ≤ p),
          ∃ σ : Equiv.Perm (Fin (2 * p + 1)),
            ((Equiv.Perm.sign σ : ℤ) : ℂ[X]) = (-1 : ℂ[X]) ^ k ∧
            ∀ x : Fin (2 * p + 1), σ x =
              if hx1 : x.1 < k then ⟨x.1 + p + 1, by omega⟩
              else if p + 1 ≤ x.1 ∧ x.1 < p + 1 + k then ⟨x.1 - (p + 1), by have := x.2; omega⟩
              else x := by
        intro k hk; induction k with
        | zero =>
          refine ⟨1, by simp, fun x => by simp⟩
        | succ k ih =>
          obtain ⟨σ, hsign, hact⟩ := ih (by omega)
          let s := sw k (by omega)
          refine ⟨s * σ, ?_, fun x => ?_⟩
          · have hne : (⟨k, by omega⟩ : Fin (2 * p + 1)) ≠ ⟨k + p + 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [map_mul, Equiv.Perm.sign_swap hne, Units.val_mul, Int.cast_mul, hsign]
            simp [pow_succ, mul_comm]
          · simp only [Equiv.Perm.mul_apply, hact x, s, sw]
            by_cases hx1 : x.1 < k
            · rw [dif_pos hx1, dif_pos (by omega : x.1 < k + 1)]
              exact Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
            · rw [dif_neg hx1]
              by_cases hx2 : p + 1 ≤ x.1 ∧ x.1 < p + 1 + k
              · rw [if_pos hx2, dif_neg (by omega : ¬ x.1 < k + 1), if_pos (by omega : p + 1 ≤ x.1 ∧ x.1 < p + 1 + (k + 1))]
                exact Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              · rw [if_neg hx2]
                by_cases hxk : x.1 = k
                · rw [dif_pos (by omega : x.1 < k + 1)]
                  have hx_eq : x = ⟨k, by omega⟩ := Fin.ext hxk
                  apply Fin.ext; conv_lhs => rw [hx_eq]
                  rw [Equiv.swap_apply_left]; dsimp only; omega
                · rw [dif_neg (by omega : ¬ x.1 < k + 1)]
                  by_cases hxk2 : x.1 = p + 1 + k
                  · rw [if_pos (by omega : p + 1 ≤ x.1 ∧ x.1 < p + 1 + (k + 1))]
                    have : x = ⟨k + p + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rw [this, Equiv.swap_apply_right]; apply Fin.ext; dsimp only; omega
                  · rw [if_neg (by omega : ¬ (p + 1 ≤ x.1 ∧ x.1 < p + 1 + (k + 1)))]
                    exact Equiv.swap_apply_of_ne_of_ne (fun h => hxk (congrArg Fin.val h))
                      (fun h => hxk2 (by have := congrArg Fin.val h; dsimp at this; omega))
      obtain ⟨σ, hsign, hact⟩ := hprod_eq p le_rfl
      have hσ_eq : σ = τ := Equiv.ext fun x => by
        rw [hact x]; simp only [τ, Equiv.coe_fn_mk]
        by_cases h1 : x.1 < p
        · rw [dif_pos h1, dif_pos h1]
        · rw [dif_neg h1, dif_neg h1]
          by_cases h2 : x.1 = p
          · rw [if_pos h2, if_neg (by omega)]; exact Fin.ext h2
          · rw [if_neg h2, if_pos (by have := x.2; omega)]
      rwa [← hσ_eq]
    let G_S : Fin (2 * p + 1) → Fin (p + 1) → ℂ[X] := fun i c =>
      Fin.cases (vecV3 p i) (fun k => matPsi p i (K.1.orderEmbOfFin K.2 k)) c
    have hBτ : B_u.submatrix id τ = fun i j =>
        if h : j.1 < p then (if i = L.1.orderEmbOfFin L.2 ⟨j.1, h⟩ then 1 else 0)
        else G_S i ⟨j.1 - p, by have := j.2; omega⟩ := by
      ext i j
      simp only [Matrix.submatrix_apply, id_eq, hBu_col]
      by_cases h1 : j.1 < p
      · have hτj : τ j = ⟨j.1 + p + 1, by omega⟩ := by simp [τ, h1]
        rw [dif_pos h1, hτj]
        simp only [show ¬ j.1 + p + 1 < p by omega, show j.1 + p + 1 ≠ p by omega, ↓reduceDIte, ↓reduceIte]
        have heq : (⟨j.1 + p + 1 - (p + 1), by omega⟩ : Fin p) = ⟨j.1, h1⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
      · rw [dif_neg h1]
        by_cases h2 : j.1 = p
        · have hτj : τ j = ⟨p, by omega⟩ := by simp [τ, h2]
          rw [hτj]; simp only [show ¬ p < p by omega, ↓reduceDIte, ↓reduceIte, G_S]
          have h0 : (⟨j.1 - p, by have := j.2; omega⟩ : Fin (p + 1)) = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          rw [h0]; rfl
        · have hτj : τ j = ⟨j.1 - (p + 1), by have := j.2; omega⟩ := by simp [τ, h1, h2]
          have hτj_val : (τ j).1 = j.1 - (p + 1) := by rw [hτj]
          have hlt : (τ j).1 < p := by rw [hτj_val]; have := j.2; omega
          rw [dif_pos hlt]
          have hsucc : (⟨j.1 - p, by have := j.2; omega⟩ : Fin (p + 1)) = Fin.succ ⟨(τ j).1, hlt⟩ :=
            Fin.ext (by dsimp only [Fin.val_succ]; omega)
          rw [hsucc]; rfl
    have hdet2 : B_u.det = (-1 : ℂ[X]) ^ p * ((-1 : ℂ[X]) ^ degSubFin L * (matS_sub p K (complSubFin L)).det) := by
      have h1 := Matrix.det_permute' τ B_u
      rw [hBτ, det_block_std_cols p L G_S] at h1
      rw [hτ_sign] at h1
      have hsq : (-1 : ℂ[X]) ^ p * (-1 : ℂ[X]) ^ p = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc B_u.det = ((-1 : ℂ[X]) ^ p * (-1 : ℂ[X]) ^ p) * B_u.det := by rw [hsq, one_mul]
        _ = (-1 : ℂ[X]) ^ p * ((-1 : ℂ[X]) ^ p * B_u.det) := by ring
        _ = _ := by rw [← h1]; rfl
    have hpoly_eq : (-1 : ℂ[X]) ^ degSubFin K * (matT_sub p L (complSubFin K)).det =
        (-1 : ℂ[X]) ^ p * ((-1 : ℂ[X]) ^ degSubFin L * (matS_sub p K (complSubFin L)).det) :=
      hdet1.symm.trans (hdet_eq.trans hdet2)
    have hcoeff := congrArg (fun P : ℂ[X] => P.coeff (p - 1)) hpoly_eq
    dsimp only at hcoeff
    have hC1 : (-1 : ℂ[X]) ^ degSubFin K = Polynomial.C ((-1 : ℂ) ^ degSubFin K) := by simp
    have hC2 : (-1 : ℂ[X]) ^ p * (-1 : ℂ[X]) ^ degSubFin L = Polynomial.C ((-1 : ℂ) ^ p * (-1 : ℂ) ^ degSubFin L) := by simp
    rw [hC1, ← mul_assoc, hC2, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hcoeff
    linear_combination hcoeff
  -- Expand both sides by linearity!
  have hβ_exp : β = ∑ L : SubFin (2 * p + 1) p, β L • (Pi.single L (1 : ℂ) : SubFin (2 * p + 1) p → ℂ) := by
    ext K; simp [Finset.sum_apply, Pi.single_apply]
  simp only [wedgePair, wedgeAdjoint, LinearMap.coe_mk, AddHom.coe_mk]
  conv_lhs => rw [hβ_exp, map_sum]
  simp_rw [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L _ => ?_
  refine Finset.sum_congr rfl fun K _ => ?_
  have hb := hbasis K L
  calc (-1 : ℂ) ^ degSubFin K * α K * (β L * TtildeMod (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p (Pi.single L 1) (complSubFin K))
      = α K * β L * ((-1 : ℂ) ^ degSubFin K * TtildeMod (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p (Pi.single L 1) (complSubFin K)) := by ring
    _ = α K * β L * ((-1 : ℂ) ^ degSubFin L * ((-1 : ℂ) ^ p * (matS_sub p K (complSubFin L)).det.coeff (p - 1))) := by rw [hb]
    _ = _ := by ring

/-- `wedgeAdjoint p` preserves the shifted grading `extModDegSubmodule → extModShiftSubmodule`. -/
lemma wedgeAdjoint_maps_deg {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    ∀ α ∈ extModDegSubmodule (2 * p + 1) p d,
      wedgeAdjoint p α ∈ extModShiftSubmodule (2 * p + 1) (p + 1) d := by
  intro α hα M hM_ne
  -- Some `K` with `α K ≠ 0` must have `(matS_sub p K M).det.coeff (p - 1) ≠ 0`.
  have hex : ∃ K : SubFin (2 * p + 1) p, α K ≠ 0 ∧ (matS_sub p K M).det.coeff (p - 1) ≠ 0 := by
    by_contra hall; push_neg at hall
    apply hM_ne
    simp only [wedgeAdjoint, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun K _ => ?_
    by_cases h0 : α K = 0
    · rw [h0, zero_mul]
    · rw [hall K h0, mul_zero, mul_zero]
  obtain ⟨K, hαK, hdet_ne⟩ := hex
  have hdK : degSubFin K = d := hα K hαK
  -- Every nonzero term in `(matS_sub p K M).det` is a scalar multiple of `X ^ (∑ M - ∑ K)`!
  rw [Matrix.det_apply, Polynomial.finset_sum_coeff] at hdet_ne
  obtain ⟨σ, _, hσ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet_ne
  have hprod_ne : (∏ i : Fin (p + 1), matS_sub p K M (σ i) i).coeff (p - 1) ≠ 0 := by
    intro h0
    apply hσ_ne
    rw [Units.smul_def, zsmul_eq_mul,
      show ((Equiv.Perm.sign σ : ℤ) : ℂ[X]) = Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) by simp,
      Polynomial.coeff_C_mul, h0, mul_zero]
  -- Each factor `i = 0` gives `c * X^(M_{σ 0})`, and `i = j.succ` gives `X^(M_{σ (j.succ)} - K_j)` with `K_j ≤ M_{σ (j.succ)}`!
  have hle : ∀ j : Fin p, (K.1.orderEmbOfFin K.2 j).1 ≤ (M.1.orderEmbOfFin M.2 (σ j.succ)).1 := fun j => by
    by_contra hlt; push_neg at hlt
    have h0 : matS_sub p K M (σ j.succ) j.succ = 0 := by
      simp [matS_sub, matPsi, show ¬ K.1.orderEmbOfFin K.2 j ≤ M.1.orderEmbOfFin M.2 (σ j.succ) from not_le.mpr hlt]
    exact hprod_ne (by rw [Finset.prod_eq_zero (f := fun i => matS_sub p K M (σ i) i) (Finset.mem_univ j.succ) h0, Polynomial.coeff_zero])
  have hprod_mon : ∏ i : Fin (p + 1), matS_sub p K M (σ i) i =
      Polynomial.C ((Nat.choose ((M.1.orderEmbOfFin M.2 (σ 0)).1 + 2) 2 : ℕ) : ℂ) *
        Polynomial.X ^ ((M.1.orderEmbOfFin M.2 (σ 0)).1 +
          ∑ j : Fin p, ((M.1.orderEmbOfFin M.2 (σ j.succ)).1 - (K.1.orderEmbOfFin K.2 j).1)) := by
    rw [Fin.prod_univ_succ]
    simp only [matS_sub, Fin.cases_zero, Fin.cases_succ, vecV3, matPsi]
    have htail : ∏ j : Fin p, (if K.1.orderEmbOfFin K.2 j ≤ M.1.orderEmbOfFin M.2 (σ j.succ)
        then Polynomial.X ^ ((M.1.orderEmbOfFin M.2 (σ j.succ)).1 - (K.1.orderEmbOfFin K.2 j).1) else (0 : ℂ[X])) =
        Polynomial.X ^ (∑ j : Fin p, ((M.1.orderEmbOfFin M.2 (σ j.succ)).1 - (K.1.orderEmbOfFin K.2 j).1)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun j _ => if_pos (hle j)
    rw [htail, pow_add, Polynomial.C_eq_natCast]; ring
  rw [hprod_mon, Polynomial.coeff_C_mul_X_pow] at hprod_ne
  have hexp : (M.1.orderEmbOfFin M.2 (σ 0)).1 +
      ∑ j : Fin p, ((M.1.orderEmbOfFin M.2 (σ j.succ)).1 - (K.1.orderEmbOfFin K.2 j).1) = p - 1 := by
    by_contra hne; exact hprod_ne (if_neg (Ne.symm hne))
  have hsum_M : (M.1.orderEmbOfFin M.2 (σ 0)).1 + ∑ j : Fin p, (M.1.orderEmbOfFin M.2 (σ j.succ)).1 = ∑ x ∈ M.1, x.1 := by
    rw [← Fin.sum_univ_succ (f := fun i : Fin (p + 1) => (M.1.orderEmbOfFin M.2 (σ i)).1)]
    have h1 : ∑ i : Fin (p + 1), (M.1.orderEmbOfFin M.2 (σ i)).1 = ∑ i : Fin (p + 1), (M.1.orderEmbOfFin M.2 i).1 :=
      Equiv.sum_comp σ fun i => (M.1.orderEmbOfFin M.2 i).1
    rw [h1]
    exact Finset.sum_bij (fun i _ => M.1.orderEmbOfFin M.2 i) (fun i _ => Finset.orderEmbOfFin_mem M.1 M.2 i)
      (fun _ _ _ _ h => (M.1.orderEmbOfFin M.2).injective h)
      (fun x hx => by
        have hm : x ∈ Set.range (M.1.orderEmbOfFin M.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨i, rfl⟩ := hm; exact ⟨i, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  have hsum_K : ∑ j : Fin p, (K.1.orderEmbOfFin K.2 j).1 = ∑ x ∈ K.1, x.1 :=
    Finset.sum_bij (fun j _ => K.1.orderEmbOfFin K.2 j) (fun j _ => Finset.orderEmbOfFin_mem K.1 K.2 j)
      (fun _ _ _ _ h => (K.1.orderEmbOfFin K.2).injective h)
      (fun x hx => by
        have hm : x ∈ Set.range (K.1.orderEmbOfFin K.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨j, rfl⟩ := hm; exact ⟨j, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  have hsub_sum : ∑ j : Fin p, ((M.1.orderEmbOfFin M.2 (σ j.succ)).1 - (K.1.orderEmbOfFin K.2 j).1) +
      ∑ j : Fin p, (K.1.orderEmbOfFin K.2 j).1 = ∑ j : Fin p, (M.1.orderEmbOfFin M.2 (σ j.succ)).1 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hle j)
  have htri : (p + 1) * p / 2 = p * (p - 1) / 2 + p := by
    cases p with
    | zero => omega
    | succ m =>
      have h1 : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      obtain ⟨a, ha⟩ := h1
      have h2 : (m + 2) * (m + 1) = 2 * (a + (m + 1)) := by linarith
      have hsub : m + 1 - 1 = m := rfl
      rw [hsub, ha, h2, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
  have hgeK : p * (p - 1) / 2 ≤ ∑ x ∈ K.1, x.1 := by
    have hlb : ∑ j : Fin p, j.1 ≤ ∑ j : Fin p, (K.1.orderEmbOfFin K.2 j).1 :=
      Finset.sum_le_sum fun j _ => by
        have hm : ∀ k : Fin p, k.1 ≤ (K.1.orderEmbOfFin K.2 k).1 := by
          intro ⟨k, hk⟩; induction k with
          | zero => exact Nat.zero_le _
          | succ k ih =>
            have hlt := (K.1.orderEmbOfFin K.2).strictMono
              (show (⟨k, by omega⟩ : Fin p) < ⟨k + 1, hk⟩ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
            have hih := ih (by omega)
            dsimp only at hih ⊢; omega
        exact hm j
    have hl : ∑ j : Fin p, j.1 = p * (p - 1) / 2 := sum_fin_val p
    omega
  have hgeM : (p + 1) * p / 2 ≤ ∑ x ∈ M.1, x.1 := by
    have hlb : ∑ i : Fin (p + 1), i.1 ≤ ∑ i : Fin (p + 1), (M.1.orderEmbOfFin M.2 i).1 :=
      Finset.sum_le_sum fun i _ => by
        have hm : ∀ k : Fin (p + 1), k.1 ≤ (M.1.orderEmbOfFin M.2 k).1 := by
          intro ⟨k, hk⟩; induction k with
          | zero => exact Nat.zero_le _
          | succ k ih =>
            have hlt := (M.1.orderEmbOfFin M.2).strictMono
              (show (⟨k, by omega⟩ : Fin (p + 1)) < ⟨k + 1, hk⟩ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
            have hih := ih (by omega)
            dsimp only at hih ⊢; omega
        exact hm i
    have hsum_M0 : ∑ i : Fin (p + 1), (M.1.orderEmbOfFin M.2 i).1 = ∑ x ∈ M.1, x.1 :=
      Finset.sum_bij (fun i _ => M.1.orderEmbOfFin M.2 i) (fun i _ => Finset.orderEmbOfFin_mem M.1 M.2 i)
        (fun _ _ _ _ h => (M.1.orderEmbOfFin M.2).injective h)
        (fun x hx => by
          have hm : x ∈ Set.range (M.1.orderEmbOfFin M.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨i, rfl⟩ := hm; exact ⟨i, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    have hl : ∑ i : Fin (p + 1), i.1 = (p + 1) * p / 2 := by simpa [Nat.add_sub_cancel] using sum_fin_val (p + 1)
    omega
  simp only [degSubFin] at hdK ⊢
  have hsub1 : p + 1 - 1 = p := Nat.add_sub_cancel p 1
  rw [hsub1, htri]
  omega

/-- Graded restriction of `wedgeAdjoint p` to degree `d`. -/
def wedgeAdjointDeg {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    extModDegSubmodule (2 * p + 1) p d →ₗ[ℂ] extModShiftSubmodule (2 * p + 1) (p + 1) d where
  toFun α := ⟨wedgeAdjoint p α.1, wedgeAdjoint_maps_deg hp d α.1 α.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private lemma finrank_quot_eq_of_equiv_dual_ker {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (S : Submodule ℂ V) (R : Submodule ℂ W) (e : S ≃ₗ[ℂ] LinearMap.ker R.subtype.dualMap) :
    Module.finrank ℂ (W ⧸ R) = Module.finrank ℂ S := by
  have h1 := Submodule.finrank_quotient_add_finrank R
  have h2 := LinearMap.finrank_range_add_finrank_ker R.subtype.dualMap
  have hsurj : Function.Surjective R.subtype.dualMap :=
    LinearMap.dualMap_surjective_iff.mpr Subtype.val_injective
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at h2
  have h3 : Module.finrank ℂ S = Module.finrank ℂ (LinearMap.ker R.subtype.dualMap) :=
    LinearEquiv.finrank_eq e
  omega

/-- **Theorem 3.13(3c, Part 2) (Exact graded Hilbert-series duality
`dim (coker T̃_{p, t^{2p+1}})_d = dim (ker S_{p, t^{2p+1}})_{p^2 + p + 1 - d}`).** -/
theorem theorem_3_13_part3c_duality {p : ℕ} (hp : 1 ≤ p) (d : ℕ) (hd : d ≤ p ^ 2 + p + 1) :
    Module.finrank ℂ (extModShiftSubmodule (2 * p + 1) (p + 1) d ⧸
        LinearMap.range (TtildeModDeg (2 * p + 1) p d hp)) =
      Module.finrank ℂ (LinearMap.ker (wedgeAdjointDeg hp (p ^ 2 + p + 1 - d))) := by
  let d' := p ^ 2 + p + 1 - d
  let Vd := extModDegSubmodule (2 * p + 1) p d
  let Wd := extModShiftSubmodule (2 * p + 1) (p + 1) d
  let Vd' := extModDegSubmodule (2 * p + 1) p d'
  let Wd' := extModShiftSubmodule (2 * p + 1) (p + 1) d'
  -- Nondegenerate bilinear pairing `B : Vd' →ₗ[ℂ] (Wd →ₗ[ℂ] ℂ)` given by `wedgePair p`!
  let pairMap : Vd' →ₗ[ℂ] (Wd →ₗ[ℂ] ℂ) :=
    { toFun := fun α =>
        { toFun := fun β => wedgePair p α.1 β.1
          map_add' := fun β₁ β₂ => by
            simp only [wedgePair, Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c β => by
            simp only [wedgePair, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; congr 1; ext K; ring }
      map_add' := fun α₁ α₂ => by
        ext β; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, wedgePair, Submodule.coe_add, Pi.add_apply]
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun K _ => by ring
      map_smul' := fun c α => by
        ext β; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, wedgePair, SetLike.val_smul, Pi.smul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun K _ => by ring }
  have hpair_inj : Function.Injective pairMap := by
    intro α₁ α₂ hEq
    apply Subtype.ext; ext K
    by_cases hK : degSubFin K = d'
    · have hM_deg : degSubFin (complSubFin K) + 1 = d := by
        have := degSubFin_add_compl p K; omega
      let β0 : Wd := ⟨(Pi.single (complSubFin K) (1 : ℂ) : SubFin (2 * p + 1) (p + 1) → ℂ), fun M hM => by
        have hMK : M = complSubFin K := by by_contra hne; exact hM (Pi.single_eq_of_ne hne _)
        rw [hMK]; exact hM_deg⟩
      have hv := congrArg (fun f : Wd →ₗ[ℂ] ℂ => f β0) hEq
      simp only [pairMap, LinearMap.coe_mk, AddHom.coe_mk, wedgePair, β0] at hv
      have heval : ∀ (α : SubFin (2 * p + 1) p → ℂ),
          ∑ J : SubFin (2 * p + 1) p, (-1 : ℂ) ^ degSubFin J * α J *
            (Pi.single (complSubFin K) (1 : ℂ) : SubFin (2 * p + 1) (p + 1) → ℂ) (complSubFin J) =
          (-1 : ℂ) ^ degSubFin K * α K := fun α => by
        rw [Finset.sum_eq_single K]
        · simp
        · intro J _ hne
          have hcne : complSubFin J ≠ complSubFin K := (complSubFin_bijective p).1.ne hne
          rw [Pi.single_eq_of_ne hcne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ K) h
      rw [heval α₁.1, heval α₂.1] at hv
      exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hv
    · have h1 : α₁.1 K = 0 := by by_contra hne; exact hK (α₁.2 K hne)
      have h2 : α₂.1 K = 0 := by by_contra hne; exact hK (α₂.2 K hne)
      rw [h1, h2]
  have hdim_eq : Module.finrank ℂ Vd' = Module.finrank ℂ Wd := by
    -- Bijection `K ↦ complSubFin K` between `{K | degSubFin K = d'}` and `{M | degSubFin M + 1 = d}`!
    let SK := Finset.univ.filter fun K : SubFin (2 * p + 1) p => degSubFin K = d'
    let SM := Finset.univ.filter fun M : SubFin (2 * p + 1) (p + 1) => degSubFin M + 1 = d
    have hcard_eq : SK.card = SM.card := by
      refine Finset.card_bij (fun K _ => complSubFin K)
        (fun K hK => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only; have := degSubFin_add_compl p K; have := (Finset.mem_filter.mp hK).2; omega⟩)
        (fun _ _ _ _ h => (complSubFin_bijective p).1 h)
        (fun M hM => by
          obtain ⟨K, rfl⟩ := (complSubFin_bijective p).2 M
          exact ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := degSubFin_add_compl p K; have := (Finset.mem_filter.mp hM).2; omega⟩, rfl⟩)
    -- `finrank Vd' = SK.card` and `finrank Wd = SM.card` via coordinate equivalences!
    let eV : Vd' ≃ₗ[ℂ] (SK → ℂ) :=
      { toFun := fun α K => α.1 K.1
        invFun := fun f => ⟨fun K => if h : K ∈ SK then f ⟨K, h⟩ else 0, fun K hK => by
          by_cases hm : K ∈ SK
          · exact (Finset.mem_filter.mp hm).2
          · exact absurd (dif_neg hm) hK⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun α => Subtype.ext (funext fun K => by
          dsimp only; by_cases hm : K ∈ SK
          · rw [dif_pos hm]
          · rw [dif_neg hm]; symm; by_contra hne
            exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.2 K hne⟩))
        right_inv := fun f => funext fun ⟨K, hK⟩ => by simp [hK] }
    let eW : Wd ≃ₗ[ℂ] (SM → ℂ) :=
      { toFun := fun β M => β.1 M.1
        invFun := fun f => ⟨fun M => if h : M ∈ SM then f ⟨M, h⟩ else 0, fun M hM => by
          by_cases hm : M ∈ SM
          · exact (Finset.mem_filter.mp hm).2
          · exact absurd (dif_neg hm) hM⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun β => Subtype.ext (funext fun M => by
          dsimp only; by_cases hm : M ∈ SM
          · rw [dif_pos hm]
          · rw [dif_neg hm]; symm; by_contra hne
            exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, β.2 M hne⟩))
        right_inv := fun f => funext fun ⟨M, hM⟩ => by simp [hM] }
    rw [LinearEquiv.finrank_eq eV, LinearEquiv.finrank_eq eW, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_coe, Fintype.card_coe, hcard_eq]
  -- Hence `pairMap : Vd' ≃ₗ[ℂ] Module.Dual ℂ Wd` is a linear isomorphism!
  have hpair_bij : Function.Bijective pairMap :=
    ⟨hpair_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq, hdim_eq]) |>.mp hpair_inj⟩
  let pairEquiv : Vd' ≃ₗ[ℂ] Module.Dual ℂ Wd := LinearEquiv.ofBijective pairMap hpair_bij
  -- Under `pairEquiv`, `ker (wedgeAdjointDeg hp d')` is linearly equivalent to `ker (R.subtype.dualMap)`!
  let R := LinearMap.range (TtildeModDeg (2 * p + 1) p d hp)
  let eKer : LinearMap.ker (wedgeAdjointDeg hp d') ≃ₗ[ℂ] LinearMap.ker (R.subtype.dualMap) :=
    { toFun := fun ⟨α, hα⟩ => ⟨pairEquiv α, by
        rw [LinearMap.mem_ker]
        ext ⟨y, hy⟩
        obtain ⟨β, rfl⟩ := hy
        simp only [LinearMap.zero_apply, pairEquiv,
          LinearEquiv.ofBijective_apply, pairMap, LinearMap.coe_mk, AddHom.coe_mk]
        change wedgePair p α.1 (TtildeMod (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p β.1) = 0
        rw [theorem_3_13_part3c_adjoint hp α.1 β.1]
        have h0 : wedgeAdjoint p α.1 = 0 := congrArg Subtype.val hα
        rw [h0]; simp [wedgePair]⟩
      invFun := fun ⟨φ, hφ0⟩ => ⟨pairEquiv.symm φ, by
        rw [LinearMap.mem_ker] at hφ0 ⊢
        apply Subtype.ext; ext M
        by_cases hM : degSubFin M + 1 = d'
        · obtain ⟨K, hKM⟩ := (complSubFin_bijective p).2 M
          have hK_deg : degSubFin K = d := by
            have := degSubFin_add_compl p K; rw [hKM] at this; omega
          let β0 : Vd := ⟨Pi.single K 1, fun J hJ => by
            have hJK : J = K := by by_contra hne; exact hJ (Pi.single_eq_of_ne hne _)
            rw [hJK]; exact hK_deg⟩
          have h0 := congrArg (fun f : R →ₗ[ℂ] ℂ => f ⟨TtildeModDeg (2 * p + 1) p d hp β0, ⟨β0, rfl⟩⟩) hφ0
          simp only [LinearMap.zero_apply] at h0
          have hφ_eq : φ = pairMap (pairEquiv.symm φ) := (pairEquiv.apply_symm_apply φ).symm
          rw [hφ_eq] at h0
          simp only [pairMap, LinearMap.coe_mk, AddHom.coe_mk] at h0
          change wedgePair p (pairEquiv.symm φ).1 (TtildeMod (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p β0.1) = 0 at h0
          rw [theorem_3_13_part3c_adjoint hp _ β0.1] at h0
          simp only [wedgePair, β0] at h0
          rw [Finset.sum_eq_single K] at h0
          · simp only [Pi.single_eq_same, mul_one, hKM] at h0
            exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))
          · intro J _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ K) h
        · by_contra hne
          exact hM (wedgeAdjoint_maps_deg hp d' (pairEquiv.symm φ).1 (pairEquiv.symm φ).2 M hne)⟩
      map_add' := fun _ _ => Subtype.ext (map_add pairEquiv _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul pairEquiv _ _)
      left_inv := fun ⟨α, _⟩ => Subtype.ext (pairEquiv.symm_apply_apply α)
      right_inv := fun ⟨φ, _⟩ => Subtype.ext (pairEquiv.apply_symm_apply φ) }
  exact finrank_quot_eq_of_equiv_dual_ker (LinearMap.ker (wedgeAdjointDeg hp d')) R eKer

/-- **Theorem 3.13(3c, Part 3) (Diagonal non-conjugacy at `p = 2`: `2/3 ≠ 3/2`).**
No diagonal rescaling `g(t^k) = c_k t^k` (`c_k ≠ 0`) on `A_5` and nonzero scalar `λ` satisfies
`(⋀^3 g) ∘ S_{2, t^5} = λ • (T̃_{2, t^5} ∘ ⋀^2 g)`. -/
theorem theorem_3_13_part3c_nonconj_p2 :
    let K1 : SubFin 5 2 := ⟨{0, 2}, by decide⟩
    let M1 : SubFin 5 3 := ⟨{0, 1, 2}, by decide⟩
    let K2 : SubFin 5 2 := ⟨{2, 3}, by decide⟩
    let M2 : SubFin 5 3 := ⟨{1, 2, 3}, by decide⟩
    TtildeMod (Polynomial.X ^ 5) 5 2 (Pi.single K1 1) M1 = -3 ∧
    wedgeAdjoint 2 (Pi.single K1 1) M1 = -2 ∧
    TtildeMod (Polynomial.X ^ 5) 5 2 (Pi.single K2 1) M2 = 2 ∧
    wedgeAdjoint 2 (Pi.single K2 1) M2 = 3 ∧
    ¬ ∃ (c : Fin 5 → ℂ) (lam : ℂ), (∀ k, c k ≠ 0) ∧ lam ≠ 0 ∧
      ∀ (K : SubFin 5 2) (M : SubFin 5 3),
        (∏ x ∈ M.1, c x) * wedgeAdjoint 2 (Pi.single K 1) M =
          lam * ((∏ x ∈ K.1, c x) * TtildeMod (Polynomial.X ^ 5) 5 2 (Pi.single K 1) M) := by
  intro K1 M1 K2 M2
  -- Compute the 4 exact matrix entries directly via `TtildeMod_eq_det_coeff` and `Matrix.det_fin_three`!
  have hK1_ord : K1.1.orderEmbOfFin K1.2 0 = 0 ∧ K1.1.orderEmbOfFin K1.2 1 = 2 := by
    have hu := Finset.orderEmbOfFin_unique K1.2
      (f := ![0, 2]) (fun i => by fin_cases i <;> decide) (by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢)
    exact ⟨by simpa using (congrFun hu 0).symm, by simpa using (congrFun hu 1).symm⟩
  have hM1_ord : M1.1.orderEmbOfFin M1.2 0 = 0 ∧ M1.1.orderEmbOfFin M1.2 1 = 1 ∧ M1.1.orderEmbOfFin M1.2 2 = 2 := by
    have hu := Finset.orderEmbOfFin_unique M1.2
      (f := ![0, 1, 2]) (fun i => by fin_cases i <;> decide) (by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢)
    exact ⟨by simpa using (congrFun hu 0).symm, by simpa using (congrFun hu 1).symm, by simpa using (congrFun hu 2).symm⟩
  have hK2_ord : K2.1.orderEmbOfFin K2.2 0 = 2 ∧ K2.1.orderEmbOfFin K2.2 1 = 3 := by
    have hu := Finset.orderEmbOfFin_unique K2.2
      (f := ![2, 3]) (fun i => by fin_cases i <;> decide) (by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢)
    exact ⟨by simpa using (congrFun hu 0).symm, by simpa using (congrFun hu 1).symm⟩
  have hM2_ord : M2.1.orderEmbOfFin M2.2 0 = 1 ∧ M2.1.orderEmbOfFin M2.2 1 = 2 ∧ M2.1.orderEmbOfFin M2.2 2 = 3 := by
    have hu := Finset.orderEmbOfFin_unique M2.2
      (f := ![1, 2, 3]) (fun i => by fin_cases i <;> decide) (by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢)
    exact ⟨by simpa using (congrFun hu 0).symm, by simpa using (congrFun hu 1).symm, by simpa using (congrFun hu 2).symm⟩
  have h1s : (1 : Fin 3) = Fin.succ 0 := rfl
  have h2s : (2 : Fin 3) = Fin.succ 1 := rfl
  have hc22 : Nat.choose 2 2 = 1 := by decide
  have hc32 : Nat.choose 3 2 = 3 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hT1 : TtildeMod (Polynomial.X ^ 5) 5 2 (Pi.single K1 1) M1 = -3 := by
    rw [TtildeMod_eq_det_coeff (p := 2) (by omega) K1 M1]
    have hdet : (matT_sub 2 K1 M1).det = Polynomial.C (-3 : ℂ) * Polynomial.X := by
      rw [Matrix.det_fin_three]
      simp only [matT_sub, hM1_ord.1, hM1_ord.2.1, hM1_ord.2.2]
      simp only [h1s, h2s, Fin.cases_zero, Fin.cases_succ, hK1_ord.1, hK1_ord.2, vecV2, matPhi]
      norm_num [Polynomial.C_neg, Polynomial.C_ofNat]
      simp only [Fin.reduceEq, ↓reduceIte]; ring
    rw [hdet, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
  have hS1 : wedgeAdjoint 2 (Pi.single K1 1) M1 = -2 := by
    simp only [wedgeAdjoint, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single K1]
    · simp only [Pi.single_eq_same, one_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num]
      have hdet : (matS_sub 2 K1 M1).det = Polynomial.C (-2 : ℂ) * Polynomial.X := by
        rw [Matrix.det_fin_three]
        simp only [matS_sub, hM1_ord.1, hM1_ord.2.1, hM1_ord.2.2]
        simp only [h1s, h2s, Fin.cases_zero, Fin.cases_succ, hK1_ord.1, hK1_ord.2, vecV3, matPsi]
        norm_num [hc22, hc32, hc42, Polynomial.C_neg, Polynomial.C_ofNat]
        simp only [Fin.reduceEq, Fin.reduceLE, ↓reduceIte]; ring
      rw [hdet, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
    · intro K _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ K1) h
  have hT2 : TtildeMod (Polynomial.X ^ 5) 5 2 (Pi.single K2 1) M2 = 2 := by
    rw [TtildeMod_eq_det_coeff (p := 2) (by omega) K2 M2]
    have hdet : (matT_sub 2 K2 M2).det = Polynomial.C (2 : ℂ) * Polynomial.X := by
      rw [Matrix.det_fin_three]
      simp only [matT_sub, hM2_ord.1, hM2_ord.2.1, hM2_ord.2.2]
      simp only [h1s, h2s, Fin.cases_zero, Fin.cases_succ, hK2_ord.1, hK2_ord.2, vecV2, matPhi]
      norm_num [Polynomial.C_ofNat]
      simp only [Fin.reduceEq, ↓reduceIte]; ring
    rw [hdet, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
  have hS2 : wedgeAdjoint 2 (Pi.single K2 1) M2 = 3 := by
    simp only [wedgeAdjoint, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single K2]
    · simp only [Pi.single_eq_same, one_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num]
      have hdet : (matS_sub 2 K2 M2).det = Polynomial.C (3 : ℂ) * Polynomial.X := by
        rw [Matrix.det_fin_three]
        simp only [matS_sub, hM2_ord.1, hM2_ord.2.1, hM2_ord.2.2]
        simp only [h1s, h2s, Fin.cases_zero, Fin.cases_succ, hK2_ord.1, hK2_ord.2, vecV3, matPsi]
        norm_num [hc32, hc42, hc52, Polynomial.C_ofNat]
        simp only [Fin.reduceLE, ↓reduceIte]; ring
      rw [hdet, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
    · intro K _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ K2) h
  refine ⟨hT1, hS1, hT2, hS2, ?_⟩
  rintro ⟨c, lam, hc, _, hconj⟩
  have h1 := hconj K1 M1
  have h2 := hconj K2 M2
  rw [hT1, hS1] at h1
  rw [hT2, hS2] at h2
  have hp1 : (∏ x ∈ M1.1, c x) = c 1 * (∏ x ∈ K1.1, c x) := by
    simp only [M1, K1]; rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_singleton]; ring
  have hp2 : (∏ x ∈ M2.1, c x) = c 1 * (∏ x ∈ K2.1, c x) := by
    simp only [M2, K2]; rw [Finset.prod_insert (by decide)]
  rw [hp1] at h1; rw [hp2] at h2
  have hK1_ne : ∏ x ∈ K1.1, c x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hc x
  have hK2_ne : ∏ x ∈ K2.1, c x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hc x
  have heq1 : c 1 * (-2) = lam * (-3) := mul_right_cancel₀ hK1_ne (by linear_combination h1)
  have heq2 : c 1 * 3 = lam * 2 := mul_right_cancel₀ hK2_ne (by linear_combination h2)
  have hc1_0 : c 1 = 0 := by linear_combination (2 * heq1 + 3 * heq2) / 5
  exact hc 1 hc1_0

/-! ## Section 4: Universal Directed-Multigraph Cauchy-Residue Kernel Family (Theorem 3.13(4)) -/

/-- Formal geometric power series `∑_{n ≥ 0} c^n t^n = (1 - c t)^{-1}` in `PowerSeries ℂ`. -/
def geomSeries (c : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => c ^ n

lemma one_sub_X_mul_geomSeries (c : ℂ) :
    (1 - PowerSeries.C c * PowerSeries.X) * geomSeries c = 1 := by
  ext n
  cases n with
  | zero =>
    simp [geomSeries, sub_mul, PowerSeries.coeff_one]
  | succ n =>
    simp [geomSeries, sub_mul, mul_assoc, PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul, pow_succ']

lemma geomSeries_mul_one_sub_X (c : ℂ) :
    geomSeries c * (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
  rw [mul_comm]; exact one_sub_X_mul_geomSeries c

/-- Plethystic generating series `∏_{b ∈ B} (1 - x_b t) / ∏_{a ∈ A} (1 - x_a t)` in `PowerSeries ℂ`. -/
def plethSeries {ι : Type*} (A B : Finset ι) (x : ι → ℂ) : PowerSeries ℂ :=
  (∏ b ∈ B, (1 - PowerSeries.C (x b) * PowerSeries.X)) * (∏ a ∈ A, geomSeries (x a))

/-- Plethystic complete homogeneous difference polynomial `h_k[A - B]`. -/
def plethH {ι : Type*} (k : ℕ) (A B : Finset ι) (x : ι → ℂ) : ℂ :=
  PowerSeries.coeff k (plethSeries A B x)

lemma plethSeries_erase_left {ι : Type*} [DecidableEq ι] {A B : Finset ι} {u : ι} (hu : u ∈ A) (x : ι → ℂ) :
    plethSeries (A.erase u) B x = (1 - PowerSeries.C (x u) * PowerSeries.X) * plethSeries A B x := by
  simp only [plethSeries]
  conv_rhs => rw [← Finset.mul_prod_erase A (fun a => geomSeries (x a)) hu]
  calc (∏ b ∈ B, (1 - PowerSeries.C (x b) * PowerSeries.X)) * ∏ a ∈ A.erase u, geomSeries (x a)
      = 1 * ((∏ b ∈ B, (1 - PowerSeries.C (x b) * PowerSeries.X)) * ∏ a ∈ A.erase u, geomSeries (x a)) := (one_mul _).symm
    _ = ((1 - PowerSeries.C (x u) * PowerSeries.X) * geomSeries (x u)) *
          ((∏ b ∈ B, (1 - PowerSeries.C (x b) * PowerSeries.X)) * ∏ a ∈ A.erase u, geomSeries (x a)) := by
        rw [one_sub_X_mul_geomSeries]
    _ = _ := by ring

lemma plethSeries_erase_right {ι : Type*} [DecidableEq ι] {A B : Finset ι} {u : ι} (hu : u ∈ B) (x : ι → ℂ) :
    plethSeries A (B.erase u) x = geomSeries (x u) * plethSeries A B x := by
  simp only [plethSeries]
  conv_rhs => rw [← Finset.mul_prod_erase B (fun b => 1 - PowerSeries.C (x b) * PowerSeries.X) hu]
  calc (∏ b ∈ B.erase u, (1 - PowerSeries.C (x b) * PowerSeries.X)) * ∏ a ∈ A, geomSeries (x a)
      = 1 * ((∏ b ∈ B.erase u, (1 - PowerSeries.C (x b) * PowerSeries.X)) * ∏ a ∈ A, geomSeries (x a)) := (one_mul _).symm
    _ = (geomSeries (x u) * (1 - PowerSeries.C (x u) * PowerSeries.X)) *
          ((∏ b ∈ B.erase u, (1 - PowerSeries.C (x b) * PowerSeries.X)) * ∏ a ∈ A, geomSeries (x a)) := by
        rw [geomSeries_mul_one_sub_X]
    _ = _ := by ring

lemma plethSeries_erase_both {ι : Type*} [DecidableEq ι] {A B : Finset ι} {u : ι}
    (huA : u ∈ A) (huB : u ∈ B) (x : ι → ℂ) :
    plethSeries (A.erase u) (B.erase u) x = plethSeries A B x := by
  rw [plethSeries_erase_left huA, plethSeries_erase_right huB, ← mul_assoc, one_sub_X_mul_geomSeries, one_mul]

private lemma poly_derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ[X]) :
    (∏ i ∈ s, f i).derivative = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * (f i).derivative := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.mul_sum, Finset.sum_insert ha,
      Finset.erase_insert ha, mul_comm (f a).derivative]
    congr 1; refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]; ring

/-- Pure-algebra polynomial Hermite residue identity: for any finite set `S ⊆ Fin q` (`1 ≤ |S|`),
injective `α : Fin q → ℂ`, and `Q ∈ ℂ[X]` of degree `≤ 2(|S| - 1)`,
`∑_{x ∈ S} (∑_{y ∈ S \ {x}} (α x - α y)⁻¹) Q(α x) Δ²(S \ {x}) = (1/2) ∑_{x ∈ S} Q'(α x) Δ²(S \ {x})`. -/
lemma hermite_residue_poly_id {q : ℕ} {α : Fin q → ℂ} (hα : Function.Injective α)
    (S : Finset (Fin q)) (hS : 1 ≤ S.card) (Q : ℂ[X]) (hdeg : Q.natDegree ≤ 2 * (S.card - 1)) :
    ∑ x ∈ S, (∑ y ∈ S.erase x, (α x - α y)⁻¹) * Q.eval (α x) * (subsetVandermonde α (S.erase x)) ^ 2 =
      (2 : ℂ)⁻¹ * ∑ x ∈ S, Q.derivative.eval (α x) * (subsetVandermonde α (S.erase x)) ^ 2 := by
  classical
  by_cases hS1 : S.card = 1
  · obtain ⟨x0, rfl⟩ := Finset.card_eq_one.mp hS1
    have hdeg0 : Q.natDegree = 0 := by simp at hdeg; omega
    have hQder : Q.derivative = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]
    simp [hQder]
  · have hS2 : 2 ≤ S.card := by omega
    let m := S.card
    let ω := omegaPoly α S
    let ωx (x : Fin q) : ℂ[X] := omegaPoly α (S.erase x)
    have hωx_ne : ∀ x ∈ S, (ωx x).eval (α x) ≠ 0 := fun x _ => by
      rw [omegaPoly_eval]
      exact Finset.prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hy).symm)
    have hωx_der : ∀ x ∈ S, (ωx x).derivative.eval (α x) = (ωx x).eval (α x) * ∑ y ∈ S.erase x, (α x - α y)⁻¹ := by
      intro x _
      have hd : (ωx x).derivative = ∑ y ∈ S.erase x, omegaPoly α ((S.erase x).erase y) := by
        rw [show ωx x = ∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C (α y)) from rfl,
          poly_derivative_finset_prod]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Polynomial.derivative_X_sub_C, mul_one]; rfl
      rw [hd, Polynomial.eval_finset_sum, omegaPoly_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [omegaPoly_eval, ← Finset.mul_prod_erase _ _ hy]
      have hne : α x - α y ≠ 0 := sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hy).symm)
      field_simp [hne]
    -- Build the Hermite interpolant `R` of degree `≤ 2m - 1` agreeing with `Q` to order 2 at every `α x` (`x ∈ S`)!
    let c0 (x : Fin q) : ℂ := Q.eval (α x) / (ωx x).eval (α x) ^ 2
    let c1 (x : Fin q) : ℂ := (Q.derivative.eval (α x) - 2 * Q.eval (α x) * ∑ y ∈ S.erase x, (α x - α y)⁻¹) / (ωx x).eval (α x) ^ 2
    let R : ℂ[X] := ∑ x ∈ S, (Polynomial.C (c0 x) + Polynomial.C (c1 x) * (Polynomial.X - Polynomial.C (α x))) * (ωx x) ^ 2
    have hdeg_C_mul : ∀ (c : ℂ) (P : ℂ[X]), (Polynomial.C c * P).degree ≤ P.degree := fun c P =>
      (Polynomial.degree_mul_le _ _).trans (by simpa using add_le_add Polynomial.degree_C_le le_rfl)
    have hR_deg : R ∈ Polynomial.degreeLT ℂ (2 * m) := by
      refine Submodule.sum_mem _ fun x hx => ?_
      rw [Polynomial.mem_degreeLT]
      have hωd : ((ωx x) ^ 2).natDegree = 2 * (m - 1) := by
        rw [Polynomial.natDegree_pow, omegaPoly_natDegree, Finset.card_erase_of_mem hx]
      have hωne : (ωx x) ^ 2 ≠ 0 := pow_ne_zero 2 (omegaPoly_ne_zero α _)
      have hlin : (Polynomial.C (c0 x) + Polynomial.C (c1 x) * (Polynomial.X - Polynomial.C (α x))).degree ≤ 1 := by
        refine le_trans (Polynomial.degree_add_le _ _) (max_le (le_trans Polynomial.degree_C_le (by norm_num)) ?_)
        refine le_trans (hdeg_C_mul _ _) ?_
        rw [Polynomial.degree_X_sub_C]
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      rw [Polynomial.degree_eq_natDegree hωne, hωd]
      refine lt_of_le_of_lt (add_le_add hlin le_rfl) ?_
      exact_mod_cast (by omega : 1 + 2 * (m - 1) < 2 * m)
    -- Show `(X - C (α x))^2 ∣ (Q - R)` for every `x ∈ S`!
    have hdvd_x : ∀ x ∈ S, (Polynomial.X - Polynomial.C (α x)) ^ 2 ∣ (Q - R) := by
      intro x hx
      have hR_eval : R.eval (α x) = Q.eval (α x) := by
        simp only [R, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow]
        rw [Finset.sum_eq_single x]
        · simp only [sub_self, mul_zero, add_zero, c0]
          exact div_mul_cancel₀ _ (pow_ne_zero 2 (hωx_ne x hx))
        · intro w _ hne
          have hz : (ωx w).eval (α x) = 0 := by
            rw [omegaPoly_eval]
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hx⟩) (sub_self _)
          rw [hz, zero_pow (by norm_num), mul_zero]
        · intro h; exact absurd hx h
      have hR_der : R.derivative.eval (α x) = Q.derivative.eval (α x) := by
        have hd : R.derivative = ∑ w ∈ S,
            (Polynomial.C (c1 w) * (ωx w) ^ 2 +
              (Polynomial.C (c0 w) + Polynomial.C (c1 w) * (Polynomial.X - Polynomial.C (α w))) *
                (2 * (ωx w) * (ωx w).derivative)) := by
          simp only [R, map_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
            Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_sub_C,
            mul_one, Polynomial.derivative_pow]
          simp only [Nat.cast_ofNat, map_ofNat]; ring
        rw [hd, Polynomial.eval_finset_sum, Finset.sum_eq_single x]
        · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_sub, Polynomial.eval_X, sub_self, mul_zero, add_zero, Polynomial.eval_ofNat,
            hωx_der x hx, c0, c1]
          have hne := hωx_ne x hx
          field_simp [hne]; ring
        · intro w _ hne
          have hz : (ωx w).eval (α x) = 0 := by
            rw [omegaPoly_eval]
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hx⟩) (sub_self _)
          simp [hz]
        · intro h; exact absurd hx h
      have hroot1 : (Q - R).IsRoot (α x) := by simp [Polynomial.IsRoot, hR_eval]
      obtain ⟨T, hT⟩ := Polynomial.dvd_iff_isRoot.mpr hroot1
      have hroot2 : T.IsRoot (α x) := by
        have hder := congrArg (fun P : ℂ[X] => P.derivative.eval (α x)) hT
        simp only [Polynomial.derivative_sub, Polynomial.eval_sub, hR_der, sub_self,
          Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          one_mul, zero_mul, add_zero] at hder
        exact hder.symm
      obtain ⟨U, hU⟩ := Polynomial.dvd_iff_isRoot.mpr hroot2
      exact ⟨U, by rw [hT, hU, pow_two, mul_assoc]⟩
    have hdvd_all : ω ^ 2 ∣ (Q - R) := by
      have hω2 : ω ^ 2 = ∏ x ∈ S, (Polynomial.X - Polynomial.C (α x)) ^ 2 := by
        simp only [ω, omegaPoly, Finset.prod_pow]
      rw [hω2]
      refine Finset.prod_dvd_of_coprime (fun a _ b _ hne => ?_) hdvd_x
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr (hα.ne hne)))).pow
    have hQR : Q = R := by
      by_contra hne
      have h1 := Polynomial.natDegree_le_of_dvd hdvd_all (sub_ne_zero.mpr hne)
      rw [Polynomial.natDegree_pow, omegaPoly_natDegree] at h1
      have hQ_mem : Q ∈ Polynomial.degreeLT ℂ (2 * m) := by
        rw [Polynomial.mem_degreeLT]
        by_cases hQ0 : Q = 0
        · rw [hQ0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hQ0]
          have hltQ : Q.natDegree < 2 * m := by omega
          exact WithBot.coe_lt_coe.mpr hltQ
      have hsub_mem := Polynomial.mem_degreeLT.mp (Submodule.sub_mem _ hQ_mem hR_deg)
      rw [Polynomial.degree_eq_natDegree (sub_ne_zero.mpr hne)] at hsub_mem
      have hlt : (Q - R).natDegree < 2 * m := WithBot.coe_lt_coe.mp hsub_mem
      omega
    -- Extract `coeff (2 * m - 1)` on `Q = R`!
    have hQ_coeff : Q.coeff (2 * m - 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hR_coeff : R.coeff (2 * m - 1) = ∑ x ∈ S, c1 x := by
      simp only [R, Polynomial.finset_sum_coeff]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [add_mul, Polynomial.coeff_add]
      have h1 : (Polynomial.C (c0 x) * (ωx x) ^ 2).coeff (2 * m - 1) = 0 := by
        rw [Polynomial.coeff_C_mul]
        have hlt : ((ωx x) ^ 2).natDegree < 2 * m - 1 := by
          rw [Polynomial.natDegree_pow, omegaPoly_natDegree, Finset.card_erase_of_mem hx]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      have h2 : (Polynomial.C (c1 x) * (Polynomial.X - Polynomial.C (α x)) * (ωx x) ^ 2).coeff (2 * m - 1) = c1 x := by
        rw [mul_assoc, Polynomial.coeff_C_mul]
        have hmon : ((Polynomial.X - Polynomial.C (α x)) * (ωx x) ^ 2).Monic :=
          (Polynomial.monic_X_sub_C _).mul ((omegaPoly_monic α _).pow 2)
        have hd : ((Polynomial.X - Polynomial.C (α x)) * (ωx x) ^ 2).natDegree = 2 * m - 1 := by
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero 2 (omegaPoly_ne_zero α _)),
            Polynomial.natDegree_X_sub_C, Polynomial.natDegree_pow, omegaPoly_natDegree,
            Finset.card_erase_of_mem hx]; omega
        rw [← hd, hmon.coeff_natDegree, mul_one]
      rw [h1, h2, zero_add]
    have hsum0 : ∑ x ∈ S, c1 x = 0 := by rw [← hR_coeff, ← hQR, hQ_coeff]
    -- Multiply `hsum0` by `(subsetVandermonde α S) ^ 2` and use `Δ(S)^2 / ω_x(α x)^2 = Δ(S \ {x})^2`!
    have hΔ_rel : ∀ x ∈ S, (subsetVandermonde α S) ^ 2 / (ωx x).eval (α x) ^ 2 = (subsetVandermonde α (S.erase x)) ^ 2 := by
      intro x hx
      have hS_ins : S = insert x (S.erase x) := (Finset.insert_erase hx).symm
      have hΔ := subsetVandermonde_insert α (S.erase x) (Finset.notMem_erase x S)
      rw [← hS_ins] at hΔ
      have hsq : ((-1 : ℂ) ^ ((S.erase x).filter fun c => c < x).card) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hne := hωx_ne x hx
      rw [hΔ]; change _ / (ωx x).eval (α x) ^ 2 = _
      have hsq_eq : ((-1 : ℂ) ^ ((S.erase x).filter fun c => c < x).card * (ωx x).eval (α x) * subsetVandermonde α (S.erase x)) ^ 2 =
          ((ωx x).eval (α x)) ^ 2 * (subsetVandermonde α (S.erase x)) ^ 2 := by
        calc _ = ((-1 : ℂ) ^ ((S.erase x).filter fun c => c < x).card) ^ 2 *
              ((ωx x).eval (α x)) ^ 2 * (subsetVandermonde α (S.erase x)) ^ 2 := by ring
          _ = _ := by rw [hsq, one_mul]
      rw [hsq_eq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hne)]
    have hmul0 : (subsetVandermonde α S) ^ 2 * ∑ x ∈ S, c1 x = 0 := by rw [hsum0, mul_zero]
    rw [Finset.mul_sum] at hmul0
    have hrew : ∑ x ∈ S, (subsetVandermonde α S) ^ 2 * c1 x =
        (∑ x ∈ S, Q.derivative.eval (α x) * (subsetVandermonde α (S.erase x)) ^ 2) -
        2 * (∑ x ∈ S, (∑ y ∈ S.erase x, (α x - α y)⁻¹) * Q.eval (α x) * (subsetVandermonde α (S.erase x)) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [c1]
      have hd := hΔ_rel x hx
      calc (subsetVandermonde α S) ^ 2 * ((Q.derivative.eval (α x) - 2 * Q.eval (α x) * ∑ y ∈ S.erase x, (α x - α y)⁻¹) / (ωx x).eval (α x) ^ 2)
          = ((subsetVandermonde α S) ^ 2 / (ωx x).eval (α x) ^ 2) *
              (Q.derivative.eval (α x) - 2 * Q.eval (α x) * ∑ y ∈ S.erase x, (α x - α y)⁻¹) := by ring
        _ = (subsetVandermonde α (S.erase x)) ^ 2 *
              (Q.derivative.eval (α x) - 2 * Q.eval (α x) * ∑ y ∈ S.erase x, (α x - α y)⁻¹) := by rw [hd]
        _ = _ := by ring
    rw [hrew] at hmul0
    linear_combination -((2 : ℂ)⁻¹ * hmul0)

/-- Ordered set partitions of a finite set `K` into `m` disjoint blocks of prescribed sizes `a : Fin m → ℕ`. -/
def OrderedPartitions {q m : ℕ} (K : Finset (Fin q)) (a : Fin m → ℕ) : Finset (Fin m → Finset (Fin q)) :=
  Finset.univ.filter fun B : Fin m → Finset (Fin q) =>
    (∀ i, (B i).card = a i) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (Finset.univ.biUnion B = K)

/-- Universal directed-multigraph kernel vector `W_{a, G, k}` evaluated on `r`-subsets `K ⊆ Fin q`
with distinct nodes `α : Fin q → ℂ`. -/
def multigraphVec {q r m E : ℕ} (a : Fin m → ℕ) (src dst : Fin E → Fin m) (k : Fin E → ℕ)
    (α : Fin q → ℂ) (K : SubFin q r) : ℂ :=
  ∑ B ∈ OrderedPartitions K.1 a,
    (∏ i : Fin m, (subsetVandermonde α (B i)) ^ 2) *
      ∏ e : Fin E, plethH (k e) (B (src e)) (B (dst e)) α

/-- Edge-factor polynomial `P_e(z)` for vertex `i` obtained by replacing `B_i'` with `B_i' \ {z}`
in `h_{k_e}[B_{src e} - B_{dst e}]`. -/
private def plethFactorPoly (k : ℕ) (isSrc isDst : Bool) (Ψ : PowerSeries ℂ) : ℂ[X] :=
  match isSrc, isDst with
  | false, false => Polynomial.C (PowerSeries.coeff k Ψ)
  | true,  true  => Polynomial.C (PowerSeries.coeff k Ψ)
  | true,  false =>
    Polynomial.C (PowerSeries.coeff k Ψ) -
      (if k = 0 then 0 else Polynomial.C (PowerSeries.coeff (k - 1) Ψ) * Polynomial.X)
  | false, true  =>
    ∑ n ∈ Finset.range (k + 1), Polynomial.C (PowerSeries.coeff (k - n) Ψ) * Polynomial.X ^ n

private lemma plethFactorPoly_natDegree (k : ℕ) (isSrc isDst : Bool) (Ψ : PowerSeries ℂ) :
    (plethFactorPoly k isSrc isDst Ψ).natDegree ≤ (if isSrc then 1 else 0) + (if isDst then k else 0) := by
  cases isSrc <;> cases isDst <;> simp only [plethFactorPoly, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
  · exact le_of_eq (Polynomial.natDegree_C _)
  · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun n hn => ?_⟩
    have hn' : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]; exact hn'
  · split_ifs with hk0
    · simp
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [Polynomial.natDegree_X]
  · simp

private lemma coeff_X_mul_geomSeries_sq (c : ℂ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * geomSeries c * geomSeries c) =
      (n : ℂ) * c ^ (n - 1) := by
  cases n with
  | zero => simp [mul_assoc]
  | succ n =>
    rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (geomSeries c) * PowerSeries.coeff j (geomSeries c)) n]
    simp only [geomSeries, PowerSeries.coeff_mk, Nat.add_sub_cancel]
    have hconst : ∀ m ∈ Finset.range (n + 1), c ^ m * c ^ (n - m) = c ^ n := fun m hm => by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Theorem 3.13(4) (Universal directed-multigraph Cauchy-residue kernel family for all `r ≥ 1`).**
Under the vertex capacity bound `outdeg_G(i) + ∑_{e = (* → i)} k_e ≤ 2 a_i`, `W_{a, G, k}` lies
in `ker(T_r^{signless}(α))` for every distinct node tuple `α : Fin q → ℂ` (hence in `K_r`). -/
theorem theorem_3_13_part4_multigraph_in_Kr {q r m E : ℕ}
    (a : Fin m → ℕ) (ha : ∑ i : Fin m, a i = r) (_ha_pos : ∀ i : Fin m, 1 ≤ a i)
    (src dst : Fin E → Fin m) (k : Fin E → ℕ)
    (hcap : ∀ i : Fin m,
      (Finset.univ.filter fun e : Fin E => src e = i).card +
        ∑ e ∈ Finset.univ.filter (fun e : Fin E => dst e = i), k e ≤ 2 * a i)
    {α : Fin q → ℂ} (hα : Function.Injective α) :
    (complementOp q r α).mulVec (multigraphVec a src dst k α) = 0 := by
  classical
  ext M
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, complementOp]
  let term_x (x : Fin q) (B : Fin m → Finset (Fin q)) : ℂ :=
    (∏ i : Fin m, (subsetVandermonde α (B i)) ^ 2) * ∏ e : Fin E, plethH (k e) (B (src e)) (B (dst e)) α
  let a_plus (i : Fin m) : Fin m → ℕ := fun j => a j + if j = i then 1 else 0
  have hlhs_split : ∑ K : SubFin q r,
        (if K.1 ⊆ M.1 then ∑ a_1 ∈ M.1 \ K.1, ∑ b ∈ K.1, (α a_1 - α b)⁻¹ else 0) *
          multigraphVec a src dst k α K =
      ∑ i : Fin m, ∑ B' ∈ OrderedPartitions M.1 (a_plus i),
        (∏ j ∈ Finset.univ.erase i, (subsetVandermonde α (B' j)) ^ 2) *
          ∑ x ∈ B' i, (∑ y ∈ (B' i).erase x, (α x - α y)⁻¹) *
            (subsetVandermonde α ((B' i).erase x)) ^ 2 *
            ∏ e : Fin E, plethH (k e) (if src e = i then (B' i).erase x else B' (src e))
              (if dst e = i then (B' i).erase x else B' (dst e)) α := by
    have hstep1 : ∑ K : SubFin q r,
          (if K.1 ⊆ M.1 then ∑ a_1 ∈ M.1 \ K.1, ∑ b ∈ K.1, (α a_1 - α b)⁻¹ else 0) *
            multigraphVec a src dst k α K =
        ∑ x ∈ M.1, ∑ B ∈ OrderedPartitions (M.1.erase x) a,
          ∑ i : Fin m, (∑ y ∈ B i, (α x - α y)⁻¹) * term_x x B := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun K : SubFin q r => K.1 ⊆ M.1))]
      · refine Finset.sum_bij (fun K hK => (sdiff_singleton_of_subset (Finset.mem_filter.mp hK).2).choose)
          (fun K hK => (sdiff_singleton_of_subset (Finset.mem_filter.mp hK).2).choose_spec.1)
          (fun K₁ hK₁ K₂ hK₂ heq => by
            dsimp only at heq
            set x₁ := (sdiff_singleton_of_subset (Finset.mem_filter.mp hK₁).2).choose
            set x₂ := (sdiff_singleton_of_subset (Finset.mem_filter.mp hK₂).2).choose
            have h1 := (sdiff_singleton_of_subset (Finset.mem_filter.mp hK₁).2).choose_spec
            have h2 := (sdiff_singleton_of_subset (Finset.mem_filter.mp hK₂).2).choose_spec
            have hk1 : K₁.1 = M.1.erase x₁ := by
              have hM1 : M.1 = insert x₁ K₁.1 := h1.2.2.2
              rw [hM1, Finset.erase_insert h1.2.1]
            have hk2 : K₂.1 = M.1.erase x₂ := by
              have hM2 : M.1 = insert x₂ K₂.1 := h2.2.2.2
              rw [hM2, Finset.erase_insert h2.2.1]
            exact Subtype.ext (by rw [hk1, hk2, heq]))
          (fun x hx => by
            let Kx : SubFin q r := ⟨M.1.erase x, by rw [Finset.card_erase_of_mem hx, M.2]; omega⟩
            have hsub : Kx.1 ⊆ M.1 := Finset.erase_subset x M.1
            refine ⟨Kx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩, ?_⟩
            dsimp only
            set y := (sdiff_singleton_of_subset hsub).choose
            have hs := (sdiff_singleton_of_subset hsub).choose_spec
            have hm1 : y ∈ M.1 \ Kx.1 := by rw [hs.2.2.1]; exact Finset.mem_singleton_self _
            have hsd : M.1 \ Kx.1 = {x} := by
              ext z; simp only [Kx, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
              exact ⟨fun ⟨hzM, hn⟩ => by by_contra hne; exact hn hne hzM, fun hz => ⟨hz ▸ hx, fun hne _ => hne hz⟩⟩
            rw [hsd, Finset.mem_singleton] at hm1; exact hm1)
          (fun K hK => by
            have hsub : K.1 ⊆ M.1 := (Finset.mem_filter.mp hK).2
            have hs := (sdiff_singleton_of_subset hsub).choose_spec
            set x := (sdiff_singleton_of_subset hsub).choose
            have hk_eq : K.1 = M.1.erase x := by
              have hM1 : M.1 = insert x K.1 := hs.2.2.2
              rw [hM1, Finset.erase_insert hs.2.1]
            rw [if_pos hsub, hs.2.2.1, Finset.sum_singleton, multigraphVec, hk_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun B hB => ?_
            have ⟨_, hdisj, hunion⟩ := (Finset.mem_filter.mp hB).2
            rw [← Finset.sum_mul]
            congr 1
            rw [← hunion, Finset.sum_biUnion (fun i _ j _ hne => hdisj i j hne)])
      · intro K _ hnot; rw [if_neg (by simpa using hnot), zero_mul]
    rw [hstep1]
    trans ∑ i : Fin m, ∑ x ∈ M.1, ∑ B ∈ OrderedPartitions (M.1.erase x) a, (∑ y ∈ B i, (α x - α y)⁻¹) * term_x x B
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p _ => ⟨fun j => if j = i then insert p.1 (p.2 i) else p.2 j, p.1⟩)
      (fun p hp => ?_)
      (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      (fun q' hq' => ?_)
      (fun p hp => ?_)
    · -- Membership in target sigma finset
      obtain ⟨hxM, hB⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hcard, hdisj, hunion⟩ := (Finset.mem_filter.mp hB).2
      have hx_not : ∀ j, p.1 ∉ p.2 j := fun j hmem => by
        have : p.1 ∈ Finset.univ.biUnion p.2 := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmem⟩
        rw [hunion] at this; exact (Finset.mem_erase.mp this).1 rfl
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩⟩, by simp⟩
      · intro j; by_cases hji : j = i
        · subst hji; simp [a_plus, Finset.card_insert_of_notMem (hx_not j), hcard j]
        · simp [a_plus, hji, hcard j]
      · intro j₁ j₂ hne
        by_cases h1 : j₁ = i
        · subst h1; simp only [↓reduceIte, if_neg hne.symm]
          exact Finset.disjoint_insert_left.mpr ⟨hx_not j₂, hdisj j₁ j₂ hne⟩
        · by_cases h2 : j₂ = i
          · subst h2; simp only [if_neg h1, ↓reduceIte]
            exact Finset.disjoint_insert_right.mpr ⟨hx_not j₁, hdisj j₁ j₂ hne⟩
          · simp only [if_neg h1, if_neg h2]; exact hdisj j₁ j₂ hne
      · ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩; by_cases hji : j = i
          · subst hji; simp only [↓reduceIte, Finset.mem_insert] at hj
            rcases hj with rfl | hzB
            · exact hxM
            · have : z ∈ M.1.erase p.1 := hunion ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hzB⟩
              exact Finset.mem_of_mem_erase this
          · simp only [if_neg hji] at hj
            have : z ∈ M.1.erase p.1 := hunion ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
            exact Finset.mem_of_mem_erase this
        · intro hzM; by_cases hzx : z = p.1
          · exact ⟨i, by simp [hzx]⟩
          · have : z ∈ Finset.univ.biUnion p.2 := hunion.symm ▸ Finset.mem_erase.mpr ⟨hzx, hzM⟩
            obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp this
            refine ⟨j, ?_⟩
            by_cases hji : j = i
            · subst hji; simp [hj]
            · simp [hji, hj]
    · -- Injectivity
      obtain ⟨_, hB₁⟩ := Finset.mem_sigma.mp hp₁
      obtain ⟨_, hB₂⟩ := Finset.mem_sigma.mp hp₂
      have hx_eq : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd heq
      have hB_eq : (fun j => if j = i then insert p₁.1 (p₁.2 i) else p₁.2 j) =
          (fun j => if j = i then insert p₂.1 (p₂.2 i) else p₂.2 j) := by
        simpa using congrArg Sigma.fst heq
      have hx1 : p₁.1 ∉ p₁.2 i := fun hm =>
        (Finset.mem_erase.mp ((Finset.mem_filter.mp hB₁).2.2.2 ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)).1 rfl
      have hx2 : p₂.1 ∉ p₂.2 i := fun hm =>
        (Finset.mem_erase.mp ((Finset.mem_filter.mp hB₂).2.2.2 ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)).1 rfl
      refine Sigma.ext hx_eq (heq_of_eq (funext fun j => ?_))
      have hj := congrFun hB_eq j
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte] at hj
        have := congrArg (fun s => s.erase p₁.1) hj
        dsimp only at this
        rwa [Finset.erase_insert hx1, hx_eq, Finset.erase_insert hx2] at this
      · simpa [hji] using hj
    · -- Surjectivity
      obtain ⟨hB', hxBi⟩ := Finset.mem_sigma.mp hq'
      obtain ⟨hcard, hdisj, hunion⟩ := (Finset.mem_filter.mp hB').2
      let B0 : Fin m → Finset (Fin q) := fun j => if j = i then (q'.1 i).erase q'.2 else q'.1 j
      have hxM : q'.2 ∈ M.1 := hunion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxBi⟩
      refine ⟨⟨q'.2, B0⟩, Finset.mem_sigma.mpr ⟨hxM, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩⟩⟩, ?_⟩
      · intro j; by_cases hji : j = i
        · subst hji; simp only [B0, ↓reduceIte, Finset.card_erase_of_mem hxBi, hcard j, a_plus]; omega
        · simp only [B0, if_neg hji, hcard j, a_plus, add_zero]
      · intro j₁ j₂ hne
        by_cases h1 : j₁ = i
        · subst h1; simp only [B0, ↓reduceIte, if_neg hne.symm]
          exact Finset.disjoint_of_subset_left (Finset.erase_subset _ _) (hdisj j₁ j₂ hne)
        · by_cases h2 : j₂ = i
          · subst h2; simp only [B0, if_neg h1, ↓reduceIte]
            exact Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (hdisj j₁ j₂ hne)
          · simp only [B0, if_neg h1, if_neg h2]; exact hdisj j₁ j₂ hne
      · ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨j, hj⟩; by_cases hji : j = i
          · subst hji; simp only [B0, ↓reduceIte, Finset.mem_erase] at hj
            exact ⟨hj.1, hunion ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj.2⟩⟩
          · simp only [B0, if_neg hji] at hj
            refine ⟨fun h => Finset.disjoint_left.mp (hdisj j i hji) hj (h ▸ hxBi),
              hunion ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩⟩
        · rintro ⟨hzne, hzM⟩
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ hzM)
          refine ⟨j, ?_⟩; by_cases hji : j = i
          · subst hji; simp [B0, hzne, hj]
          · simp [B0, hji, hj]
      · refine Sigma.ext (funext fun j => ?_) (heq_of_eq rfl)
        by_cases hji : j = i
        · subst hji; simp [B0, Finset.insert_erase hxBi]
        · simp [B0, hji]
    · -- Term equality
      obtain ⟨_, hB⟩ := Finset.mem_sigma.mp hp
      have hx_not : p.1 ∉ p.2 i := fun hm =>
        (Finset.mem_erase.mp ((Finset.mem_filter.mp hB).2.2.2 ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)).1 rfl
      simp only [term_x, ↓reduceIte, Finset.erase_insert hx_not]
      have hprod_split : ∏ j : Fin m, (subsetVandermonde α (p.2 j)) ^ 2 =
          (subsetVandermonde α (p.2 i)) ^ 2 * ∏ j ∈ Finset.univ.erase i, (subsetVandermonde α (p.2 j)) ^ 2 :=
        (Finset.mul_prod_erase Finset.univ (fun j => (subsetVandermonde α (p.2 j)) ^ 2) (Finset.mem_univ i)).symm
      have hprod_er : ∏ j ∈ Finset.univ.erase i, (subsetVandermonde α (if j = i then insert p.1 (p.2 i) else p.2 j)) ^ 2 =
          ∏ j ∈ Finset.univ.erase i, (subsetVandermonde α (p.2 j)) ^ 2 :=
        Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
      have hpleth_eq : ∏ e : Fin E, plethH (k e) (if src e = i then p.2 i else if src e = i then insert p.1 (p.2 i) else p.2 (src e))
            (if dst e = i then p.2 i else if dst e = i then insert p.1 (p.2 i) else p.2 (dst e)) α =
          ∏ e : Fin E, plethH (k e) (p.2 (src e)) (p.2 (dst e)) α :=
        Finset.prod_congr rfl fun e _ => by
          by_cases hs : src e = i <;> by_cases hd : dst e = i <;> simp [hs, hd]
      rw [hprod_er, hpleth_eq, hprod_split]; ring
  rw [hlhs_split]
  -- Step 2: For each `(i, B')`, apply `hermite_residue_poly_id` to `S = B' i` and `Q = ∏ e, plethFactorPoly ...`!
  have hinner_id : ∀ (i : Fin m) (B' : Fin m → Finset (Fin q)), B' ∈ OrderedPartitions M.1 (a_plus i) →
      ∑ x ∈ B' i, (∑ y ∈ (B' i).erase x, (α x - α y)⁻¹) * (subsetVandermonde α ((B' i).erase x)) ^ 2 *
          ∏ e : Fin E, plethH (k e) (if src e = i then (B' i).erase x else B' (src e))
            (if dst e = i then (B' i).erase x else B' (dst e)) α =
      (2 : ℂ)⁻¹ * ∑ x ∈ B' i, (subsetVandermonde α ((B' i).erase x)) ^ 2 *
        ∑ e : Fin E,
          ((if dst e = i then (1 : ℂ) else 0) - (if src e = i then (1 : ℂ) else 0)) *
            PowerSeries.coeff (k e) (PowerSeries.X * geomSeries (α x) *
              plethSeries (if src e = i then (B' i).erase x else B' (src e))
                (if dst e = i then (B' i).erase x else B' (dst e)) α) *
            ∏ e' ∈ Finset.univ.erase e,
              plethH (k e') (if src e' = i then (B' i).erase x else B' (src e'))
                (if dst e' = i then (B' i).erase x else B' (dst e')) α := by
    intro i B' hB'
    have hcard_i : (B' i).card = a i + 1 := by
      have := (Finset.mem_filter.mp hB').2.1 i; simpa [a_plus] using this
    let Ψe (e : Fin E) : PowerSeries ℂ := plethSeries (B' (src e)) (B' (dst e)) α
    let Pe (e : Fin E) : ℂ[X] := plethFactorPoly (k e) (decide (src e = i)) (decide (dst e = i)) (Ψe e)
    let Q : ℂ[X] := ∏ e : Fin E, Pe e
    have hQ_deg : Q.natDegree ≤ 2 * ((B' i).card - 1) := by
      rw [hcard_i, Nat.add_sub_cancel]
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      calc ∑ e : Fin E, (Pe e).natDegree
          ≤ ∑ e : Fin E, ((if decide (src e = i) then 1 else 0) + (if decide (dst e = i) then k e else 0)) :=
            Finset.sum_le_sum fun e _ => plethFactorPoly_natDegree (k e) (decide (src e = i)) (decide (dst e = i)) (Ψe e)
        _ = (Finset.univ.filter fun e : Fin E => src e = i).card +
              ∑ e ∈ Finset.univ.filter (fun e : Fin E => dst e = i), k e := by
            rw [Finset.sum_add_distrib, Finset.sum_filter]
            congr 1
            · rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              exact Finset.sum_congr rfl fun e _ => by by_cases h : src e = i <;> simp [h]
            · exact Finset.sum_congr rfl fun e _ => by by_cases h : dst e = i <;> simp [h]
        _ ≤ 2 * a i := hcap i
    have hPe_eval : ∀ (e : Fin E) (x : Fin q), x ∈ B' i →
        (Pe e).eval (α x) = plethH (k e) (if src e = i then (B' i).erase x else B' (src e))
          (if dst e = i then (B' i).erase x else B' (dst e)) α := by
      intro e x hx
      simp only [Pe, Ψe, plethH]
      by_cases hs : src e = i <;> by_cases hd : dst e = i
      · simp only [hs, hd, ↓reduceIte, decide_true, plethFactorPoly, Polynomial.eval_C]
        rw [plethSeries_erase_both hx hx]
      · simp only [hs, hd, ↓reduceIte, decide_true, decide_false, plethFactorPoly, Polynomial.eval_sub,
          Polynomial.eval_C]
        rw [plethSeries_erase_left hx]
        cases hk : k e with
        | zero => simp [sub_mul]
        | succ k' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, sub_mul, map_sub]
          rw [one_mul, mul_comm _ PowerSeries.X, mul_assoc PowerSeries.X, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
          ring
      · simp only [hs, hd, ↓reduceIte, decide_true, decide_false, plethFactorPoly, Polynomial.eval_finset_sum,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [plethSeries_erase_right hx, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => PowerSeries.coeff u (geomSeries (α x)) * PowerSeries.coeff v (plethSeries (B' (src e)) (B' i) α))]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [geomSeries, PowerSeries.coeff_mk]; ring
      · simp only [hs, hd, ↓reduceIte, decide_false, plethFactorPoly, Polynomial.eval_C]
    have hPe_der : ∀ (e : Fin E) (x : Fin q), x ∈ B' i →
        (Pe e).derivative.eval (α x) =
          ((if dst e = i then (1 : ℂ) else 0) - (if src e = i then (1 : ℂ) else 0)) *
            PowerSeries.coeff (k e) (PowerSeries.X * geomSeries (α x) *
              plethSeries (if src e = i then (B' i).erase x else B' (src e))
                (if dst e = i then (B' i).erase x else B' (dst e)) α) := by
      intro e x hx
      simp only [Pe, Ψe]
      by_cases hs : src e = i <;> by_cases hd : dst e = i
      · simp [hs, hd, plethFactorPoly]
      · simp only [hs, hd, ↓reduceIte, decide_true, decide_false, plethFactorPoly, zero_sub, neg_one_mul]
        rw [plethSeries_erase_left hx, ← mul_assoc, mul_assoc PowerSeries.X, geomSeries_mul_one_sub_X, mul_one]
        cases hk : k e with
        | zero => simp [PowerSeries.coeff_zero_X_mul]
        | succ k' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.derivative_sub,
            Polynomial.derivative_C, Polynomial.derivative_mul, Polynomial.derivative_X,
            zero_mul, zero_add, mul_one, Polynomial.eval_neg, Polynomial.eval_C,
            PowerSeries.coeff_succ_X_mul, zero_sub]
      · simp only [hs, hd, ↓reduceIte, decide_true, decide_false, plethFactorPoly, sub_zero, one_mul]
        rw [plethSeries_erase_right hx, ← mul_assoc]
        rw [PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => PowerSeries.coeff u (PowerSeries.X * geomSeries (α x) * geomSeries (α x)) * PowerSeries.coeff v (plethSeries (B' (src e)) (B' i) α))]
        simp_rw [coeff_X_mul_geomSeries_sq]
        rw [map_sum, Polynomial.eval_finset_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
        ring
      · simp [hs, hd, plethFactorPoly]
    have hQ_eval : ∀ x ∈ B' i, Q.eval (α x) = ∏ e : Fin E, plethH (k e) (if src e = i then (B' i).erase x else B' (src e))
        (if dst e = i then (B' i).erase x else B' (dst e)) α := fun x hx => by
      simp only [Q, Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun e _ => hPe_eval e x hx
    have hQ_der : ∀ x ∈ B' i, Q.derivative.eval (α x) =
        ∑ e : Fin E,
          ((if dst e = i then (1 : ℂ) else 0) - (if src e = i then (1 : ℂ) else 0)) *
            PowerSeries.coeff (k e) (PowerSeries.X * geomSeries (α x) *
              plethSeries (if src e = i then (B' i).erase x else B' (src e))
                (if dst e = i then (B' i).erase x else B' (dst e)) α) *
            ∏ e' ∈ Finset.univ.erase e,
              plethH (k e') (if src e' = i then (B' i).erase x else B' (src e'))
                (if dst e' = i then (B' i).erase x else B' (dst e')) α := fun x hx => by
      have hd := poly_derivative_finset_prod (Finset.univ : Finset (Fin E)) Pe
      rw [show Q.derivative = ∑ e : Fin E, (∏ e' ∈ Finset.univ.erase e, Pe e') * (Pe e).derivative from by
        simpa [Q] using hd, Polynomial.eval_finset_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_prod, hPe_der e x hx, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun e' _ => hPe_eval e' x hx
    have hres := hermite_residue_poly_id hα (B' i) (by omega) Q hQ_deg
    have hL : ∑ x ∈ B' i, (∑ y ∈ (B' i).erase x, (α x - α y)⁻¹) * (subsetVandermonde α ((B' i).erase x)) ^ 2 *
          ∏ e : Fin E, plethH (k e) (if src e = i then (B' i).erase x else B' (src e))
            (if dst e = i then (B' i).erase x else B' (dst e)) α =
        ∑ x ∈ B' i, (∑ y ∈ (B' i).erase x, (α x - α y)⁻¹) * Q.eval (α x) * (subsetVandermonde α ((B' i).erase x)) ^ 2 :=
      Finset.sum_congr rfl fun x hx => by rw [hQ_eval x hx]; ring
    have hR : (2 : ℂ)⁻¹ * ∑ x ∈ B' i, Q.derivative.eval (α x) * (subsetVandermonde α ((B' i).erase x)) ^ 2 =
        (2 : ℂ)⁻¹ * ∑ x ∈ B' i, (subsetVandermonde α ((B' i).erase x)) ^ 2 *
          ∑ e : Fin E,
            ((if dst e = i then (1 : ℂ) else 0) - (if src e = i then (1 : ℂ) else 0)) *
              PowerSeries.coeff (k e) (PowerSeries.X * geomSeries (α x) *
                plethSeries (if src e = i then (B' i).erase x else B' (src e))
                  (if dst e = i then (B' i).erase x else B' (dst e)) α) *
              ∏ e' ∈ Finset.univ.erase e,
                plethH (k e') (if src e' = i then (B' i).erase x else B' (src e'))
                  (if dst e' = i then (B' i).erase x else B' (dst e')) α := by
      congr 1; exact Finset.sum_congr rfl fun x hx => by rw [hQ_der x hx, mul_comm]
    rw [hL, hres, hR]
  -- Step 3: Reindex every `(B' ∈ OrderedPartitions M (a_plus i), x ∈ B' i)` back to `(x ∈ M, B ∈ OrderedPartitions (M \ {x}) a)`
  -- and watch `∑ i, ((if dst e = i then 1 else 0) - (if src e = i then 1 else 0)) = 1 - 1 = 0` cancel identically!
  have hstep3 : ∀ i : Fin m,
      ∑ B' ∈ OrderedPartitions M.1 (a_plus i),
        (∏ j ∈ Finset.univ.erase i, (subsetVandermonde α (B' j)) ^ 2) *
          ∑ x ∈ B' i, (∑ y ∈ (B' i).erase x, (α x - α y)⁻¹) *
            (subsetVandermonde α ((B' i).erase x)) ^ 2 *
            ∏ e : Fin E, plethH (k e) (if src e = i then (B' i).erase x else B' (src e))
              (if dst e = i then (B' i).erase x else B' (dst e)) α =
      (2 : ℂ)⁻¹ * ∑ x ∈ M.1, ∑ B ∈ OrderedPartitions (M.1.erase x) a,
        (∏ j : Fin m, (subsetVandermonde α (B j)) ^ 2) *
          ∑ e : Fin E,
            ((if dst e = i then (1 : ℂ) else 0) - (if src e = i then (1 : ℂ) else 0)) *
              PowerSeries.coeff (k e) (PowerSeries.X * geomSeries (α x) * plethSeries (B (src e)) (B (dst e)) α) *
              ∏ e' ∈ Finset.univ.erase e, plethH (k e') (B (src e')) (B (dst e')) α := by
    intro i
    have hrew : ∑ B' ∈ OrderedPartitions M.1 (a_plus i),
          (∏ j ∈ Finset.univ.erase i, (subsetVandermonde α (B' j)) ^ 2) *
            ∑ x ∈ B' i, (∑ y ∈ (B' i).erase x, (α x - α y)⁻¹) *
              (subsetVandermonde α ((B' i).erase x)) ^ 2 *
              ∏ e : Fin E, plethH (k e) (if src e = i then (B' i).erase x else B' (src e))
                (if dst e = i then (B' i).erase x else B' (dst e)) α =
        (2 : ℂ)⁻¹ * ∑ B' ∈ OrderedPartitions M.1 (a_plus i), ∑ x ∈ B' i,
          (∏ j ∈ Finset.univ.erase i, (subsetVandermonde α (B' j)) ^ 2) *
            (subsetVandermonde α ((B' i).erase x)) ^ 2 *
            ∑ e : Fin E,
              ((if dst e = i then (1 : ℂ) else 0) - (if src e = i then (1 : ℂ) else 0)) *
                PowerSeries.coeff (k e) (PowerSeries.X * geomSeries (α x) *
                  plethSeries (if src e = i then (B' i).erase x else B' (src e))
                    (if dst e = i then (B' i).erase x else B' (dst e)) α) *
                ∏ e' ∈ Finset.univ.erase e,
                  plethH (k e') (if src e' = i then (B' i).erase x else B' (src e'))
                    (if dst e' = i then (B' i).erase x else B' (dst e')) α := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B' hB' => ?_
      rw [hinner_id i B' hB', ← mul_assoc, mul_comm _ (2 : ℂ)⁻¹, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hrew]; congr 1
    -- Same sigma bijection `(B', x) ↔ (x, B)` in reverse!
    rw [Finset.sum_sigma', Finset.sum_sigma']
    symm
    refine Finset.sum_bij
      (fun p _ => ⟨fun j => if j = i then insert p.1 (p.2 i) else p.2 j, p.1⟩)
      (fun p hp => ?_)
      (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      (fun q' hq' => ?_)
      (fun p hp => ?_)
    · obtain ⟨hxM, hB⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hcard, hdisj, hunion⟩ := (Finset.mem_filter.mp hB).2
      have hx_not : ∀ j, p.1 ∉ p.2 j := fun j hmem =>
        (Finset.mem_erase.mp (hunion ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmem⟩)).1 rfl
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩⟩, by simp⟩
      · intro j; by_cases hji : j = i
        · subst hji; simp [a_plus, Finset.card_insert_of_notMem (hx_not j), hcard j]
        · simp [a_plus, hji, hcard j]
      · intro j₁ j₂ hne
        by_cases h1 : j₁ = i
        · subst h1; simp only [↓reduceIte, if_neg hne.symm]
          exact Finset.disjoint_insert_left.mpr ⟨hx_not j₂, hdisj j₁ j₂ hne⟩
        · by_cases h2 : j₂ = i
          · subst h2; simp only [if_neg h1, ↓reduceIte]
            exact Finset.disjoint_insert_right.mpr ⟨hx_not j₁, hdisj j₁ j₂ hne⟩
          · simp only [if_neg h1, if_neg h2]; exact hdisj j₁ j₂ hne
      · ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩; by_cases hji : j = i
          · subst hji; simp only [↓reduceIte, Finset.mem_insert] at hj
            rcases hj with rfl | hzB; exact hxM
            exact Finset.mem_of_mem_erase (hunion ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hzB⟩)
          · simp only [if_neg hji] at hj
            exact Finset.mem_of_mem_erase (hunion ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
        · intro hzM; by_cases hzx : z = p.1
          · exact ⟨i, by simp [hzx]⟩
          · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ Finset.mem_erase.mpr ⟨hzx, hzM⟩)
            refine ⟨j, ?_⟩
            by_cases hji : j = i
            · subst hji; simp [hj]
            · simp [hji, hj]
    · obtain ⟨_, hB₁⟩ := Finset.mem_sigma.mp hp₁
      obtain ⟨_, hB₂⟩ := Finset.mem_sigma.mp hp₂
      have hx_eq : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd heq
      have hB_eq : (fun j => if j = i then insert p₁.1 (p₁.2 i) else p₁.2 j) =
          (fun j => if j = i then insert p₂.1 (p₂.2 i) else p₂.2 j) := by simpa using congrArg Sigma.fst heq
      have hx1 : p₁.1 ∉ p₁.2 i := fun hm =>
        (Finset.mem_erase.mp ((Finset.mem_filter.mp hB₁).2.2.2 ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)).1 rfl
      have hx2 : p₂.1 ∉ p₂.2 i := fun hm =>
        (Finset.mem_erase.mp ((Finset.mem_filter.mp hB₂).2.2.2 ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)).1 rfl
      refine Sigma.ext hx_eq (heq_of_eq (funext fun j => ?_))
      have hj := congrFun hB_eq j
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte] at hj
        have := congrArg (fun s => s.erase p₁.1) hj
        dsimp only at this
        rwa [Finset.erase_insert hx1, hx_eq, Finset.erase_insert hx2] at this
      · simpa [hji] using hj
    · obtain ⟨hB', hxBi⟩ := Finset.mem_sigma.mp hq'
      obtain ⟨hcard, hdisj, hunion⟩ := (Finset.mem_filter.mp hB').2
      let B0 : Fin m → Finset (Fin q) := fun j => if j = i then (q'.1 i).erase q'.2 else q'.1 j
      have hxM : q'.2 ∈ M.1 := hunion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxBi⟩
      refine ⟨⟨q'.2, B0⟩, Finset.mem_sigma.mpr ⟨hxM, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩⟩⟩, ?_⟩
      · intro j; by_cases hji : j = i
        · subst hji; simp only [B0, ↓reduceIte, Finset.card_erase_of_mem hxBi, hcard j, a_plus]; omega
        · simp only [B0, if_neg hji, hcard j, a_plus, add_zero]
      · intro j₁ j₂ hne
        by_cases h1 : j₁ = i
        · subst h1; simp only [B0, ↓reduceIte, if_neg hne.symm]
          exact Finset.disjoint_of_subset_left (Finset.erase_subset _ _) (hdisj j₁ j₂ hne)
        · by_cases h2 : j₂ = i
          · subst h2; simp only [B0, if_neg h1, ↓reduceIte]
            exact Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (hdisj j₁ j₂ hne)
          · simp only [B0, if_neg h1, if_neg h2]; exact hdisj j₁ j₂ hne
      · ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨j, hj⟩; by_cases hji : j = i
          · subst hji; simp only [B0, ↓reduceIte, Finset.mem_erase] at hj
            exact ⟨hj.1, hunion ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj.2⟩⟩
          · simp only [B0, if_neg hji] at hj
            refine ⟨fun h => Finset.disjoint_left.mp (hdisj j i hji) hj (h ▸ hxBi),
              hunion ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩⟩
        · rintro ⟨hzne, hzM⟩
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ hzM)
          refine ⟨j, ?_⟩; by_cases hji : j = i
          · subst hji; simp [B0, hzne, hj]
          · simp [B0, hji, hj]
      · refine Sigma.ext (funext fun j => ?_) (heq_of_eq rfl)
        by_cases hji : j = i
        · subst hji; simp [B0, Finset.insert_erase hxBi]
        · simp [B0, hji]
    · obtain ⟨_, hB⟩ := Finset.mem_sigma.mp hp
      have hx_not : p.1 ∉ p.2 i := fun hm =>
        (Finset.mem_erase.mp ((Finset.mem_filter.mp hB).2.2.2 ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)).1 rfl
      simp only [↓reduceIte, Finset.erase_insert hx_not]
      have hprod_er : ∏ j ∈ Finset.univ.erase i, (subsetVandermonde α (if j = i then insert p.1 (p.2 i) else p.2 j)) ^ 2 =
          ∏ j ∈ Finset.univ.erase i, (subsetVandermonde α (p.2 j)) ^ 2 :=
        Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
      have hprod_split : (∏ j ∈ Finset.univ.erase i, (subsetVandermonde α (p.2 j)) ^ 2) * (subsetVandermonde α (p.2 i)) ^ 2 =
          ∏ j : Fin m, (subsetVandermonde α (p.2 j)) ^ 2 := by
        rw [mul_comm]; exact Finset.mul_prod_erase Finset.univ (fun j => (subsetVandermonde α (p.2 j)) ^ 2) (Finset.mem_univ i)
      rw [hprod_er, hprod_split]
      congr 1; refine Finset.sum_congr rfl fun e _ => ?_
      have hpe : plethSeries (if src e = i then p.2 i else if src e = i then insert p.1 (p.2 i) else p.2 (src e))
            (if dst e = i then p.2 i else if dst e = i then insert p.1 (p.2 i) else p.2 (dst e)) α =
          plethSeries (p.2 (src e)) (p.2 (dst e)) α := by
        by_cases hs : src e = i <;> by_cases hd : dst e = i <;> simp [hs, hd]
      have hpr : ∏ e' ∈ Finset.univ.erase e, plethH (k e')
            (if src e' = i then p.2 i else if src e' = i then insert p.1 (p.2 i) else p.2 (src e'))
            (if dst e' = i then p.2 i else if dst e' = i then insert p.1 (p.2 i) else p.2 (dst e')) α =
          ∏ e' ∈ Finset.univ.erase e, plethH (k e') (p.2 (src e')) (p.2 (dst e')) α :=
        Finset.prod_congr rfl fun e' _ => by
          by_cases hs : src e' = i <;> by_cases hd : dst e' = i <;> simp [hs, hd]
      rw [hpe, hpr]
  simp_rw [hstep3]
  rw [← Finset.mul_sum]
  suffices h0 : ∑ i : Fin m, ∑ x ∈ M.1, ∑ B ∈ OrderedPartitions (M.1.erase x) a,
      (∏ j : Fin m, (subsetVandermonde α (B j)) ^ 2) *
        ∑ e : Fin E,
          ((if dst e = i then (1 : ℂ) else 0) - (if src e = i then (1 : ℂ) else 0)) *
            PowerSeries.coeff (k e) (PowerSeries.X * geomSeries (α x) * plethSeries (B (src e)) (B (dst e)) α) *
            ∏ e' ∈ Finset.univ.erase e, plethH (k e') (B (src e')) (B (dst e')) α = 0 by
    rw [h0, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun B _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  suffices h1 : ∑ e : Fin E, ∑ i : Fin m,
      ((if dst e = i then (1 : ℂ) else 0) - (if src e = i then (1 : ℂ) else 0)) *
        PowerSeries.coeff (k e) (PowerSeries.X * geomSeries (α x) * plethSeries (B (src e)) (B (dst e)) α) *
        ∏ e' ∈ Finset.univ.erase e, plethH (k e') (B (src e')) (B (dst e')) α = 0 by
    rw [h1, mul_zero]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hfac : ∑ i : Fin m,
      ((if dst e = i then (1 : ℂ) else 0) - (if src e = i then (1 : ℂ) else 0)) *
        PowerSeries.coeff (k e) (PowerSeries.X * geomSeries (α x) * plethSeries (B (src e)) (B (dst e)) α) *
        ∏ e' ∈ Finset.univ.erase e, plethH (k e') (B (src e')) (B (dst e')) α =
      (∑ i : Fin m, ((if dst e = i then (1 : ℂ) else 0) - (if src e = i then (1 : ℂ) else 0))) *
        (PowerSeries.coeff (k e) (PowerSeries.X * geomSeries (α x) * plethSeries (B (src e)) (B (dst e)) α) *
          ∏ e' ∈ Finset.univ.erase e, plethH (k e') (B (src e')) (B (dst e')) α) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfac, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), sub_self, zero_mul]

/-! ## Section 5: Global `ℚ/ℂ` Closure Through `p ∈ {1..6}` and Native Lean Kernel Closure for `p ≤ 4` (Theorem 3.13(1)) -/

/-- Ring-homomorphism casting of an integral exterior polynomial `ExtPolyR ℤ r` into `ExtPoly r = ExtPolyR ℂ r`. -/
def extCastInt {r : ℕ} (ω : ExtPolyR ℤ r) : ExtPoly r :=
  ω.mapRange (Int.cast : ℤ → ℂ) Int.cast_zero

lemma extCastInt_single {r : ℕ} (S : SubNat r) (c : ℤ) :
    extCastInt (Finsupp.single S c) = Finsupp.single S (c : ℂ) := by
  ext T; simp [extCastInt, Finsupp.single_apply]

lemma extCastInt_add {r : ℕ} (u v : ExtPolyR ℤ r) :
    extCastInt (u + v) = extCastInt u + extCastInt v := by
  ext T; simp [extCastInt]

lemma extCastInt_smul {r : ℕ} (c : ℤ) (u : ExtPolyR ℤ r) :
    extCastInt (c • u) = (c : ℂ) • extCastInt u := by
  ext T; simp [extCastInt]

lemma extCastInt_sum {ι : Type*} {r : ℕ} (s : Finset ι) (f : ι → ExtPolyR ℤ r) :
    extCastInt (∑ i ∈ s, f i) = ∑ i ∈ s, extCastInt (f i) := by
  ext T; simp [extCastInt, Finsupp.finset_sum_apply]

lemma extCastInt_TtildeR (r : ℕ) (ω : ExtPolyR ℤ r) :
    extCastInt (TtildeR (R := ℤ) r ω) = Ttilde r (extCastInt ω) := by
  conv_lhs => rw [← Finsupp.sum_single ω, Finsupp.sum, map_sum, extCastInt_sum]
  conv_rhs => rw [← Finsupp.sum_single ω, Finsupp.sum, extCastInt_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [extCastInt_single, TtildeR_single, TtildeR_single, extCastInt_smul]
  congr 1
  unfold TtildeBasis
  split_ifs with hr0
  · ext T; simp [extCastInt]
  · rw [extCastInt_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    cases hsh : shiftSubset S A with
    | none => ext T; simp [extCastInt]
    | some S' =>
      rw [extCastInt_smul]
      congr 1
      · simp
      · unfold wedgeMonoBasis; dsimp only
        by_cases hnot : r - 1 - A.card ∉ S'.1
        · rw [dif_pos hnot, dif_pos hnot, extCastInt_smul, extCastInt_single]; simp
        · rw [dif_neg hnot, dif_neg hnot]; ext T; simp [extCastInt]

private lemma qBinom_gt_zero {n k : ℕ} (h : n < k) : qBinom n k = 0 := by
  unfold qBinom
  apply Finset.sum_eq_zero
  intro K _
  have h1 : K.1.card ≤ n := (Finset.card_le_univ K.1).trans (by simp)
  omega

private lemma qBinom_self (n : ℕ) : qBinom n n = 1 := by
  have h := qBinom_symm (n := n) (k := n) le_rfl
  rw [Nat.sub_self, qBinom_zero_right] at h
  exact h.symm

/-- Degree bound for the MacMahon `q`-Catalan polynomial `C_p(q)`: `natDegree ≤ p * (p - 1)`. -/
lemma qCatalan_natDegree_le (p : ℕ) : (qCatalan p).natDegree ≤ p * (p - 1) := by
  -- Prove `natDegree (qBinom n k) ≤ k * (n - k)` by induction on `n`!
  have hqb_deg : ∀ n k, k ≤ n → (qBinom n k).natDegree ≤ k * (n - k) := by
    intro n; induction n with
    | zero => intro k hk; have : k = 0 := by omega
              subst this; rw [qBinom_zero_right]; simp
    | succ n ih =>
      intro k hk
      cases k with
      | zero => rw [qBinom_zero_right]; simp
      | succ k =>
        by_cases hkn : k + 1 = n + 1
        · have hke : k = n := by omega
          subst hke; rw [qBinom_self]; simp
        · rw [qBinom_pascal_bot n k]
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · have h2 := ih k (by omega)
            have hle : k * (n - k) ≤ (k + 1) * (n + 1 - (k + 1)) := by
              have hsub : n + 1 - (k + 1) = n - k := by omega
              rw [hsub]; exact Nat.mul_le_mul_right _ (Nat.le_succ k)
            omega
          · have h1 := ih (k + 1) (by omega)
            refine le_trans (Polynomial.natDegree_mul_le) ?_
            rw [Polynomial.natDegree_X_pow]
            have : (k + 1) * (n + 1 - (k + 1)) = (k + 1) + (k + 1) * (n - (k + 1)) := by
              have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
              rw [hsub, Nat.mul_succ, add_comm]
            omega
  cases p with
  | zero =>
    rw [qCatalan, show 2 * 0 = 0 from rfl, qBinom_zero_right, qBinom_gt_zero (by omega : 0 < 1)]; simp
  | succ m =>
    let qn : ℤ[X] := ∑ j ∈ Finset.range (m + 2), Polynomial.X ^ j
    have hfac : qn * qCatalan (m + 1) = qBinom (2 * (m + 1)) (m + 1) := qCatalan_mul_qNum (m + 1)
    by_cases hC0 : qCatalan (m + 1) = 0
    · rw [hC0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have hqn_deg : qn.natDegree = m + 1 := by
        have hle : qn.natDegree ≤ m + 1 := by
          refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
          rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun j hj => ?_⟩
          dsimp only [Function.comp_apply]
          rw [Polynomial.natDegree_X_pow]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcf : qn.coeff (m + 1) = 1 := by
          simp only [qn, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
          rw [Finset.sum_eq_single (m + 1)]
          · simp
          · intro j _ hne; exact if_neg (Ne.symm hne)
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
        exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hcf]; norm_num))
      have hqn_monic : qn.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hqn_deg]
        simp only [qn, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single (m + 1)]
        · simp
        · intro j _ hne; exact if_neg (Ne.symm hne)
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
      have hmul_deg := hqn_monic.natDegree_mul' hC0
      rw [hfac, hqn_deg] at hmul_deg
      have hqb := hqb_deg (2 * (m + 1)) (m + 1) (by omega)
      have hsub : 2 * (m + 1) - (m + 1) = m + 1 := by omega
      rw [hsub] at hqb
      have hsub2 : m + 1 - 1 = m := rfl
      rw [hsub2]
      nlinarith

/-- **General exact-integer certificate lifting theorem (ZERO modular assumptions).**
Given for each degree `0 ≤ d ≤ p(p - 1)` a family of `c_d = [q^d] C_p(q)` exact integer
kernel vectors `v d j ∈ ker(T̃_p)` homogeneous of degree `d` whose evaluation on `c_d`
nilpotent columns `cols d i ∈ SubFin (2p + 1) p` has nonzero exact integer determinant,
ALL global `ℂ`-closure properties of Theorem 3.13(1) follow unconditionally! -/
theorem global_closure_from_Z_certs {p : ℕ} (hp : 1 ≤ p)
    (c : ℕ → ℕ)
    (hc_eq : ∀ d, (c d : ℤ) = (qCatalan p).coeff d)
    (v : ∀ d, d ≤ p * (p - 1) → Fin (c d) → ExtPolyR ℤ p)
    (hdeg : ∀ d (hd : d ≤ p * (p - 1)) (j : Fin (c d)) (S : SubNat p),
      S ∈ (v d hd j).support → degSubNat S = d)
    (hker : ∀ d (hd : d ≤ p * (p - 1)) (j : Fin (c d)),
      TtildeR (R := ℤ) p (v d hd j) = 0)
    (cols : ∀ d, d ≤ p * (p - 1) → Fin (c d) → SubFin (2 * p + 1) p)
    (hdet : ∀ d (hd : d ≤ p * (p - 1)),
      (Matrix.of fun (i j : Fin (c d)) =>
        v d hd j ⟨(cols d hd i).1.map Fin.valEmbedding, by rw [Finset.card_map, (cols d hd i).2]⟩).det ≠ 0) :
    -- (1) Exact global kernel dimension `dim_ℂ K_p = C_p`
    Module.finrank ℂ (LinearMap.ker (Ttilde p)) = catalan p ∧
    -- (2) Exact graded Hilbert series `dim_ℂ (K_p)_d = [q^d] C_p(q)` for ALL `d : ℕ` (including `0` for `d > p(p-1)`)
    (∀ d : ℕ, ((Module.finrank ℂ (LinearMap.ker (TtildeDeg p d hp)) : ℕ) : ℤ) = (qCatalan p).coeff d) ∧
    -- (3) Global vanishing above degree `p(p - 1)`
    (∀ d : ℕ, p * (p - 1) < d → LinearMap.ker (TtildeDeg p d hp) = ⊥) ∧
    -- (4) Nilpotent projection `(⋀^p π_{t^{2p+1}})|_{K_p}` is injective
    Function.Injective ((extProj (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p).comp (LinearMap.ker (Ttilde p)).subtype) ∧
    -- (5) Universal lower bound `dim ker L^{signless}(2p + 1, p)(α) ≥ C_p` for EVERY distinct node tuple `α`
    (∀ α : Fin (2 * p + 1) → ℂ, Function.Injective α →
      catalan p ≤ Module.finrank ℂ (LinearMap.ker (logDerivMat false (2 * p + 1) p α).mulVecLin)) ∧
    -- (6) Zariski-generic equality `= C_p`
    (∃ P : MvPolynomial (Fin (2 * p + 1)) ℂ, P ≠ 0 ∧
      ∀ α : Fin (2 * p + 1) → ℂ, Function.Injective α → MvPolynomial.eval α P ≠ 0 →
        Module.finrank ℂ (LinearMap.ker (logDerivMat false (2 * p + 1) p α).mulVecLin) = catalan p) := by
  classical
  -- Step 1: Total count of certified vectors `∑_{d ≤ p(p-1)} c d = C_p`.
  let D := p * (p - 1)
  have hsum_c : ∑ d ∈ Finset.range (D + 1), c d = catalan p := by
    have hZ : ((∑ d ∈ Finset.range (D + 1), c d : ℕ) : ℤ) = (catalan p : ℤ) := by
      rw [Nat.cast_sum]
      simp_rw [hc_eq]
      have hev := qCatalan_eval_one p
      rw [← hev, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (qCatalan_natDegree_le p))]
      simp only [one_pow, mul_one]; rfl
    exact_mod_cast hZ
  -- Index all `C_p` certified vectors by `Idx := Σ d : Fin (D + 1), Fin (c d.1)`.
  let Idx := Σ d : Fin (D + 1), Fin (c d.1)
  have hcard_Idx : Fintype.card Idx = catalan p := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range c (D + 1), hsum_c]
  let vecC (idx : Idx) : ExtPoly p := extCastInt (v idx.1.1 (Nat.lt_succ_iff.mp idx.1.2) idx.2)
  have hvec_ker : ∀ idx : Idx, vecC idx ∈ LinearMap.ker (Ttilde p) := fun idx => by
    rw [LinearMap.mem_ker]
    change Ttilde p (extCastInt (v idx.1.1 _ idx.2)) = 0
    rw [← extCastInt_TtildeR, hker]; ext T; simp [extCastInt]
  have hproj_eval : ∀ (ω : ExtPoly p) (M : SubFin (2 * p + 1) p),
      extProj (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p ω M =
        ω ⟨M.1.map Fin.valEmbedding, by rw [Finset.card_map, M.2]⟩ := by
    intro ω M
    conv_lhs => rw [← Finsupp.sum_single ω, Finsupp.sum, map_sum]
    rw [Finset.sum_apply]
    let S0 : SubNat p := ⟨M.1.map Fin.valEmbedding, by rw [Finset.card_map, M.2]⟩
    by_cases hS0 : S0 ∈ ω.support
    · rw [Finset.sum_eq_single S0]
      · rw [show Finsupp.single S0 (ω S0) = ω S0 • Finsupp.single S0 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
          map_smul, Pi.smul_apply, smul_eq_mul, extProj_X_pow_single, if_pos rfl, mul_one]
      · intro S _ hne
        rw [show Finsupp.single S (ω S) = ω S • Finsupp.single S 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
          map_smul, Pi.smul_apply, smul_eq_mul, extProj_X_pow_single, if_neg (fun h => hne (Subtype.ext h.symm)), mul_zero]
      · intro h; exact absurd hS0 h
    · rw [Finsupp.notMem_support_iff.mp hS0]
      refine Finset.sum_eq_zero fun S hS => ?_
      have hne : S ≠ S0 := fun h => hS0 (h ▸ hS)
      rw [show Finsupp.single S (ω S) = ω S • Finsupp.single S 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
        map_smul, Pi.smul_apply, smul_eq_mul, extProj_X_pow_single, if_neg (fun h => hne (Subtype.ext h.symm)), mul_zero]
  -- Step 2: The projections `extProj (X^(2p+1)) (vecC idx)` are `ℂ`-linearly independent across ALL `idx : Idx`!
  have hproj_li : LinearIndependent ℂ (fun idx : Idx => extProj (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p (vecC idx)) := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum idx0
    -- Fix `d0 = idx0.1`, evaluate `hsum` at `cols d0 i` for each `i : Fin (c d0.1)`.
    -- First show `cols d0 i` has degree `d0`? Actually: evaluate `hsum` on `M` with `degSubFin M = d0`,
    -- wait: every nonzero entry of `vecC idx` has `degSubNat = idx.1.1`, so `extProj (vecC idx) M` is nonzero ONLY IF `degSubFin M = idx.1.1`!
    -- Therefore restricting `hsum` to `{M | degSubFin M = d0}` kills ALL `idx.1 ≠ d0`, leaving ONLY `d = d0`!
    have hdeg_proj : ∀ (idx : Idx) (M : SubFin (2 * p + 1) p),
        extProj (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p (vecC idx) M ≠ 0 → degSubFin M = idx.1.1 := by
      intro idx M hne
      rw [hproj_eval] at hne
      have hsupp : (⟨M.1.map Fin.valEmbedding, by rw [Finset.card_map, M.2]⟩ : SubNat p) ∈
          (v idx.1.1 (Nat.lt_succ_iff.mp idx.1.2) idx.2).support := by
        rw [Finsupp.mem_support_iff]; intro h0
        apply hne; simp [vecC, extCastInt, h0]
      have hd := hdeg idx.1.1 (Nat.lt_succ_iff.mp idx.1.2) idx.2 _ hsupp
      simpa only [degSubNat, degSubFin, Finset.sum_map, Fin.valEmbedding_apply] using hd
    have hd0_sum : ∑ j : Fin (c idx0.1.1), coeff ⟨idx0.1, j⟩ •
        extProj (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p (vecC ⟨idx0.1, j⟩) = 0 := by
      ext M
      by_cases hM : degSubFin M = idx0.1.1
      · have h0 := congrFun hsum M
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
        rw [← h0, Fintype.sum_sigma]
        symm
        rw [Finset.sum_eq_single idx0.1]
        · intro d _ hne
          refine Finset.sum_eq_zero fun j _ => ?_
          have hz : extProj (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p (vecC ⟨d, j⟩) M = 0 := by
            by_contra hnz; exact hne (Fin.ext (by have := hdeg_proj ⟨d, j⟩ M hnz; dsimp only at this; omega))
          rw [hz, mul_zero]
        · intro h; exact absurd (Finset.mem_univ idx0.1) h
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hz : extProj (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p (vecC ⟨idx0.1, j⟩) M = 0 := by
          by_contra hnz; exact hM (hdeg_proj ⟨idx0.1, j⟩ M hnz)
        rw [hz, mul_zero]
    -- Evaluate `hd0_sum` at `cols idx0.1.1 _ i` to get `M_C.mulVec w = 0`, where `M_C.det ≠ 0`!
    let hd0 := Nat.lt_succ_iff.mp idx0.1.2
    let M_Z : Matrix (Fin (c idx0.1.1)) (Fin (c idx0.1.1)) ℤ :=
      Matrix.of fun i j => v idx0.1.1 hd0 j ⟨(cols idx0.1.1 hd0 i).1.map Fin.valEmbedding, by rw [Finset.card_map, (cols idx0.1.1 hd0 i).2]⟩
    let M_C : Matrix (Fin (c idx0.1.1)) (Fin (c idx0.1.1)) ℂ := M_Z.map (Int.cast : ℤ → ℂ)
    have hdet_C : M_C.det ≠ 0 := by
      have hmap : M_C.det = (M_Z.det : ℂ) := ((Int.castRingHom ℂ).map_det M_Z).symm
      rw [hmap]; exact Int.cast_ne_zero.mpr (hdet idx0.1.1 hd0)
    have hmul0 : M_C.mulVec (fun j => coeff ⟨idx0.1, j⟩) = 0 := by
      ext i
      have h0 := congrFun hd0_sum (cols idx0.1.1 hd0 i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hproj_eval, vecC, extCastInt,
        Finsupp.mapRange_apply] at h0
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M_C, M_Z, Matrix.map_apply, Matrix.of_apply]
      rw [← h0]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hw0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_C hmul0
    exact congrFun hw0 idx0.2
  -- Therefore the vectors `⟨vecC idx, hvec_ker idx⟩` in `ker (Ttilde p)` are also `ℂ`-linearly independent!
  have hvec_li : LinearIndependent ℂ (fun idx : Idx => (⟨vecC idx, hvec_ker idx⟩ : LinearMap.ker (Ttilde p))) :=
    LinearIndependent.of_comp ((extProj (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p).comp (LinearMap.ker (Ttilde p)).subtype) hproj_li
  -- Combine with Theorem 3.12's universal ceiling `FiniteDimensional ∧ finrank ℂ (ker (Ttilde p)) ≤ catalan p`!
  obtain ⟨hfin_ker, hceil⟩ := theorem_3_12_global_ceiling hp
  haveI : FiniteDimensional ℂ (LinearMap.ker (Ttilde p)) := hfin_ker
  have hge : catalan p ≤ Module.finrank ℂ (LinearMap.ker (Ttilde p)) := by
    rw [← hcard_Idx]; exact hvec_li.fintype_card_le_finrank
  have hdim_eq : Module.finrank ℂ (LinearMap.ker (Ttilde p)) = catalan p := le_antisymm hceil hge
  -- Therefore `fun idx => ⟨vecC idx, hvec_ker idx⟩` is a BASIS of `ker (Ttilde p)`!
  have hspan_top : Submodule.span ℂ (Set.range fun idx : Idx => (⟨vecC idx, hvec_ker idx⟩ : LinearMap.ker (Ttilde p))) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hvec_li, hcard_Idx, hdim_eq]
  -- (4) Injectivity of `extProj (X^(2p+1))` on `ker (Ttilde p)`!
  have hinj_proj : Function.Injective ((extProj (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p).comp (LinearMap.ker (Ttilde p)).subtype) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx_mem : x ∈ Submodule.span ℂ (Set.range fun idx : Idx => (⟨vecC idx, hvec_ker idx⟩ : LinearMap.ker (Ttilde p))) := by
      rw [hspan_top]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx_mem
    obtain ⟨f, rfl⟩ := hx_mem
    rw [Finsupp.sum_fintype f (fun i a => a • (⟨vecC i, hvec_ker i⟩ : LinearMap.ker (Ttilde p))) (fun _ => zero_smul _ _), map_sum] at hx
    simp_rw [map_smul] at hx
    have hf0 : ∀ idx : Idx, f idx = 0 := Fintype.linearIndependent_iff.mp hproj_li f hx
    rw [Finsupp.sum_fintype f (fun i a => a • (⟨vecC i, hvec_ker i⟩ : LinearMap.ker (Ttilde p))) (fun _ => zero_smul _ _)]
    exact Finset.sum_eq_zero fun idx _ => by rw [hf0 idx, zero_smul]
  -- (2) & (3) Exact graded dimensions for EVERY `d : ℕ`!
  have hdeg_span : ∀ (d : ℕ) (ω : ExtPoly p), ω ∈ LinearMap.ker (Ttilde p) →
      (∀ S ∈ ω.support, degSubNat S = d) →
      (D < d → ω = 0) ∧
      (∀ hd : d ≤ D, ∃ coeff : Fin (c d) → ℂ, ω = ∑ j : Fin (c d), coeff j • vecC ⟨⟨d, Nat.lt_succ_of_le hd⟩, j⟩) := by
    intro d ω hω hω_deg
    have hmem : (⟨ω, hω⟩ : LinearMap.ker (Ttilde p)) ∈
        Submodule.span ℂ (Set.range fun idx : Idx => (⟨vecC idx, hvec_ker idx⟩ : LinearMap.ker (Ttilde p))) := by
      rw [hspan_top]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨f, hf⟩ := hmem
    have hω_eq : ω = ∑ idx : Idx, f idx • vecC idx := by
      rw [Finsupp.sum_fintype f (fun i a => a • (⟨vecC i, hvec_ker i⟩ : LinearMap.ker (Ttilde p))) (fun _ => zero_smul _ _)] at hf
      have := congrArg Subtype.val hf
      simpa only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] using this.symm
    -- Homogeneous component projection: for every `d' ≠ d`, the `d'`-component of `ω` is `0`, forcing `f ⟨d', j⟩ = 0`!
    have hf_zero : ∀ idx : Idx, idx.1.1 ≠ d → f idx = 0 := by
      intro idx hne
      have hcomp0 : ∑ j : Fin (c idx.1.1), f ⟨idx.1, j⟩ • vecC ⟨idx.1, j⟩ = 0 := by
        ext S
        by_cases hS : degSubNat S = idx.1.1
        · have hωS : ω S = 0 := by
            by_contra hnz; exact hne (hS.symm.trans (hω_deg S (Finsupp.mem_support_iff.mpr hnz)))
          have h1 := congrArg (fun u : ExtPoly p => u S) hω_eq
          dsimp only at h1
          rw [hωS, Finsupp.finset_sum_apply, Fintype.sum_sigma] at h1
          simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at h1 ⊢
          rw [h1, Finset.sum_eq_single idx.1]
          · intro d' _ hdne
            refine Finset.sum_eq_zero fun j _ => ?_
            have hz : vecC ⟨d', j⟩ S = 0 := by
              by_contra hnz
              have hsupp : S ∈ (v d'.1 (Nat.lt_succ_iff.mp d'.2) j).support := by
                rw [Finsupp.mem_support_iff]; intro h0; exact hnz (by simp [vecC, extCastInt, h0])
              exact hdne (Fin.ext ((hdeg d'.1 _ j S hsupp).symm.trans hS))
            rw [hz, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hz : vecC ⟨idx.1, j⟩ S = 0 := by
            by_contra hnz
            have hsupp : S ∈ (v idx.1.1 (Nat.lt_succ_iff.mp idx.1.2) j).support := by
              rw [Finsupp.mem_support_iff]; intro h0; exact hnz (by simp [vecC, extCastInt, h0])
            exact hS (hdeg idx.1.1 _ j S hsupp)
          rw [hz, mul_zero]
      -- Apply `hvec_li` to `fun idx' => if idx'.1 = idx.1 then f idx' else 0`!
      have hlin0 : ∑ idx' : Idx, (if idx'.1 = idx.1 then f idx' else 0) • (⟨vecC idx', hvec_ker idx'⟩ : LinearMap.ker (Ttilde p)) = 0 := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
        rw [Fintype.sum_sigma, Finset.sum_eq_single idx.1]
        · simpa using hcomp0
        · intro d' _ hdne; refine Finset.sum_eq_zero fun j _ => by simp [hdne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h := Fintype.linearIndependent_iff.mp hvec_li _ hlin0 idx
      simpa using h
    refine ⟨fun hgt => ?_, fun hd => ?_⟩
    · rw [hω_eq]; refine Finset.sum_eq_zero fun idx _ => by
        rw [hf_zero idx (by have := idx.1.2; omega), zero_smul]
    · refine ⟨fun j => f ⟨⟨d, Nat.lt_succ_of_le hd⟩, j⟩, ?_⟩
      rw [hω_eq, Fintype.sum_sigma, Finset.sum_eq_single ⟨d, Nat.lt_succ_of_le hd⟩]
      · intro d' _ hdne
        refine Finset.sum_eq_zero fun j _ => by
          rw [hf_zero ⟨d', j⟩ (fun h => hdne (Fin.ext h)), zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hvanish : ∀ d : ℕ, D < d → LinearMap.ker (TtildeDeg p d hp) = ⊥ := fun d hgt => by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hker_x : x.1 ∈ LinearMap.ker (Ttilde p) := by
      rw [LinearMap.mem_ker] at hx ⊢; exact congrArg Subtype.val hx
    exact Subtype.ext ((hdeg_span d x.1 hker_x x.2).1 hgt)
  have hhilb : ∀ d : ℕ, ((Module.finrank ℂ (LinearMap.ker (TtildeDeg p d hp)) : ℕ) : ℤ) = (qCatalan p).coeff d := by
    intro d
    by_cases hd : d ≤ D
    · rw [← hc_eq d]
      suffices hfd_eq : Module.finrank ℂ (LinearMap.ker (TtildeDeg p d hp)) = c d by exact_mod_cast hfd_eq
      let dFin : Fin (D + 1) := ⟨d, Nat.lt_succ_of_le hd⟩
      let toKerD : (Fin (c d) → ℂ) →ₗ[ℂ] LinearMap.ker (TtildeDeg p d hp) :=
        { toFun := fun coeff =>
            ⟨⟨∑ j : Fin (c d), coeff j • vecC ⟨dFin, j⟩, fun S hS => by
                obtain ⟨j, _, hjS⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hS)
                have hnz : vecC ⟨dFin, j⟩ S ≠ 0 := fun h0 =>
                  (Finsupp.mem_support_iff.mp (Finsupp.support_smul hjS)) h0
                have hsupp : S ∈ (v d hd j).support := by
                  rw [Finsupp.mem_support_iff]; intro h0; exact hnz (by simp [vecC, extCastInt, dFin, h0])
                exact hdeg d hd j S hsupp⟩,
              Subtype.ext (by
                change Ttilde p (∑ j : Fin (c d), coeff j • vecC ⟨dFin, j⟩) = 0
                rw [map_sum]; exact Finset.sum_eq_zero fun j _ => by
                  rw [map_smul, hvec_ker ⟨dFin, j⟩, smul_zero])⟩
          map_add' := fun a b => Subtype.ext (Subtype.ext (by
            simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]))
          map_smul' := fun r a => Subtype.ext (Subtype.ext (by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul])) }
      have hto_inj : Function.Injective toKerD := by
        rw [injective_iff_map_eq_zero]; intro g hg
        have hg_val : ∑ j : Fin (c d), g j • vecC ⟨dFin, j⟩ = 0 :=
          congrArg (fun u : LinearMap.ker (TtildeDeg p d hp) => u.1.1) hg
        have hlin0 : ∑ idx : Idx, (if h : idx.1.1 = d then g (h ▸ idx.2) else 0) •
            (⟨vecC idx, hvec_ker idx⟩ : LinearMap.ker (Ttilde p)) = 0 := by
          apply Subtype.ext
          simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
          rw [Fintype.sum_sigma, Finset.sum_eq_single dFin]
          · simp only [dFin, ↓reduceDIte]; exact hg_val
          · intro d' _ hdne
            refine Finset.sum_eq_zero fun j _ => by
              rw [dif_neg (fun h => hdne (Fin.ext h)), zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
        ext j0
        have h := Fintype.linearIndependent_iff.mp hvec_li _ hlin0 ⟨dFin, j0⟩
        simp only [dFin, ↓reduceDIte] at h; exact h
      have hto_surj : Function.Surjective toKerD := fun x => by
        have hker_x : x.1.1 ∈ LinearMap.ker (Ttilde p) := by
          rw [LinearMap.mem_ker]; exact congrArg Subtype.val x.2
        obtain ⟨coeff, hcoeff⟩ := (hdeg_span d x.1.1 hker_x x.1.2).2 hd
        exact ⟨coeff, Subtype.ext (Subtype.ext hcoeff.symm)⟩
      have hEq := LinearEquiv.finrank_eq (LinearEquiv.ofBijective toKerD ⟨hto_inj, hto_surj⟩)
      rw [Module.finrank_pi, Fintype.card_fin] at hEq
      exact hEq.symm
    · push_neg at hd
      rw [hvanish d hd, finrank_bot, Nat.cast_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (qCatalan_natDegree_le p) hd)).symm
  -- (5) Universal lower bound `dim ker L^{signless}(2p + 1, p)(α) ≥ C_p` via Zariski specialization!
  have huniv_lb : ∀ α : Fin (2 * p + 1) → ℂ, Function.Injective α →
      catalan p ≤ Module.finrank ℂ (LinearMap.ker (logDerivMat false (2 * p + 1) p α).mulVecLin) := by
    intro α hα
    let Ω := omegaPoly α Finset.univ
    have hsp := theorem_3_12_zariski_specialization (q := 2 * p + 1) (r := p) hp (LinearMap.ker (Ttilde p))
      (le_refl _) hinj_proj (omegaPoly_monic α Finset.univ)
      (by rw [omegaPoly_natDegree, Finset.card_univ, Fintype.card_fin])
    rw [hdim_eq] at hsp
    obtain ⟨E_r, E_rp1, hsim⟩ := theorem_3_12_similarity (q := 2 * p + 1) (r := p) hp hα
    have hker_sim : Module.finrank ℂ (LinearMap.ker (TtildeMod Ω (2 * p + 1) p)) =
        Module.finrank ℂ (LinearMap.ker (complementOp (2 * p + 1) p α).mulVecLin) := by
      let eK : LinearMap.ker (TtildeMod Ω (2 * p + 1) p) ≃ₗ[ℂ]
          LinearMap.ker (complementOp (2 * p + 1) p α).mulVecLin :=
        { toFun := fun ⟨v, hv⟩ => ⟨E_r v, by
            rw [LinearMap.mem_ker]
            have h := congrFun (congrArg DFunLike.coe hsim) v
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
            rw [← h, hv, map_zero]⟩
          invFun := fun ⟨w, hw⟩ => ⟨E_r.symm w, by
            rw [LinearMap.mem_ker]; apply E_rp1.injective
            have h := congrFun (congrArg DFunLike.coe hsim) (E_r.symm w)
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
            rw [h, hw, map_zero]⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
          left_inv := fun ⟨v, _⟩ => Subtype.ext (E_r.symm_apply_apply v)
          right_inv := fun ⟨w, _⟩ => Subtype.ext (E_r.apply_symm_apply w) }
      exact LinearEquiv.finrank_eq eK
    have hdim_comp : Module.finrank ℂ (LinearMap.ker (TtildeMod Ω (2 * p + 1) p)) =
        Module.finrank ℂ (LinearMap.ker (logDerivMat false (2 * p + 1) p α).mulVecLin) := by
      rw [hker_sim]
      let eR : SubFin (2 * p + 1) (p + 1) ≃ SubFin (2 * p + 1) p :=
        { toFun := fun M => ⟨M.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, M.2]; omega⟩
          invFun := fun I => ⟨I.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega⟩
          left_inv := fun M => Subtype.ext (compl_compl M.1)
          right_inv := fun I => Subtype.ext (compl_compl I.1) }
      let eC : SubFin (2 * p + 1) p ≃ SubFin (2 * p + 1) (p + 1) := eR.symm
      have hmat : complementOp (2 * p + 1) p α = (logDerivMat false (2 * p + 1) p α)ᵀ.reindex eR.symm eC.symm := by
        ext M K; simp only [Matrix.reindex_apply, Equiv.symm_symm, eR, eC, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        exact complementOp_eq_transpose_logDeriv (q := 2 * p + 1) (p := p) (by omega) α M K
      have hrk : (complementOp (2 * p + 1) p α).rank = (logDerivMat false (2 * p + 1) p α).rank := by
        rw [hmat, Matrix.rank_reindex, Matrix.rank_transpose]
      have hrn1 := LinearMap.finrank_range_add_finrank_ker (complementOp (2 * p + 1) p α).mulVecLin
      have hrn2 := LinearMap.finrank_range_add_finrank_ker (logDerivMat false (2 * p + 1) p α).mulVecLin
      change (complementOp (2 * p + 1) p α).rank + _ = _ at hrn1
      change (logDerivMat false (2 * p + 1) p α).rank + _ = _ at hrn2
      rw [hrk] at hrn1
      omega
    exact hsp.trans_eq hdim_comp
  -- (6) Zariski-generic equality `= C_p`!
  obtain ⟨P, hP_ne, hP_ub⟩ := theorem_3_11_generic_upper_square false hp
  refine ⟨hdim_eq, hhilb, hvanish, hinj_proj, huniv_lb, ⟨P, hP_ne, fun α hα hP => le_antisymm (hP_ub α hα hP) (huniv_lb α hα)⟩⟩

/-! ### Computable Sparse Exact-Integer Evaluator for Native Lean Kernel Closure (`p ∈ {1, 2, 3, 4}`, ZERO `native_decide`) -/

/-- Lexicographic order on `List ℕ` for canonical sparse-vector combining. -/
def listLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then listLt as bs else decide (a < b)

/-- Insert-and-merge a `(key, coeff)` term into a sparse list `List (List ℕ × ℤ)`. -/
def addSparseTerm (k : List ℕ) (v : ℤ) : List (List ℕ × ℤ) → List (List ℕ × ℤ)
  | [] => if v = 0 then [] else [(k, v)]
  | (k', v') :: rest =>
    if k = k' then
      let s := v + v'
      if s = 0 then rest else (k', s) :: rest
    else if listLt k k' then
      if v = 0 then (k', v') :: rest else (k, v) :: (k', v') :: rest
    else
      (k', v') :: addSparseTerm k v rest

/-- Generate all `(shifted_list, num_shifted)` choices for shifting a subset of elements of `xs` by `+1`. -/
def shiftChoices : List ℕ → List (List ℕ × ℕ)
  | [] => [([], 0)]
  | x :: xs =>
    let rest := shiftChoices xs
    (rest.map fun p => (x :: p.1, p.2)) ++ (rest.map fun p => ((x + 1) :: p.1, p.2 + 1))

/-- Strict-sortedness check on `List ℕ`. -/
def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSorted (b :: rest)

/-- Insert `m` into a strictly sorted list `ys`, returning `some (sorted_list, (-1)^count_lt)` or `none` if `m ∈ ys`. -/
def insertSortedWithSign (m : ℕ) : List ℕ → ℤ → Option (List ℕ × ℤ)
  | [], sgn => some ([m], sgn)
  | y :: ys, sgn =>
    if m < y then some (m :: y :: ys, sgn)
    else if m = y then none
    else match insertSortedWithSign m ys (-sgn) with
      | none => none
      | some (zs, sgn') => some (y :: zs, sgn')

/-- Apply `T̃_p` to one sparse basis term `(xs, c)` and accumulate into `acc`. -/
def evalTtildeAtom (p : ℕ) (xs : List ℕ) (c : ℤ) (acc : List (List ℕ × ℤ)) : List (List ℕ × ℤ) :=
  (shiftChoices xs).foldl (fun a pair =>
    let ys := pair.1
    let k := pair.2
    if k < p && isStrictSorted ys then
      match insertSortedWithSign (p - 1 - k) ys 1 with
      | none => a
      | some (zs, sgn) =>
        let coeff : ℤ := c * ((-1 : ℤ) ^ k * ((p - k : ℕ) : ℤ) * sgn)
        addSparseTerm zs coeff a
    else a) acc

/-- Apply `T̃_p` to an entire sparse integer vector `vec : List (List ℕ × ℤ)`. -/
def evalTtildeSparse (p : ℕ) (vec : List (List ℕ × ℤ)) : List (List ℕ × ℤ) :=
  vec.foldl (fun a term => evalTtildeAtom p term.1 term.2 a) []

/-- Check that every basis list in `vec` has length `p`, is strictly sorted, and has exact degree `d`. -/
def checkSparseDeg (p d : ℕ) (vec : List (List ℕ × ℤ)) : Bool :=
  vec.all fun term =>
    decide (term.1.length = p) && isStrictSorted term.1 &&
    decide (term.1.sum - p * (p - 1) / 2 = d)

/-- Lookup the integer coefficient of `key` in a sparse list (summing all matching entries). -/
def sparseCoeff (vec : List (List ℕ × ℤ)) (key : List ℕ) : ℤ :=
  vec.foldl (fun acc term => if term.1 = key then acc + term.2 else acc) 0

private lemma isStrictSorted_iff_pairwise (l : List ℕ) :
    isStrictSorted l = true ↔ l.Pairwise (· < ·) := by
  induction l with
  | nil => simp [isStrictSorted]
  | cons a rest ih =>
    cases rest with
    | nil => simp [isStrictSorted]
    | cons b bs =>
      simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq, ih, List.pairwise_cons]
      constructor
      · rintro ⟨hab, hb, hbs⟩
        refine ⟨fun x hx => ?_, hb, hbs⟩
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact hab
        · exact lt_trans hab (hb x hxs)
      · rintro ⟨ha, hb, hbs⟩
        exact ⟨ha b (by simp), hb, hbs⟩

/-- Convert a strictly sorted list `xs` of length `r` and integer `c` into a single `ExtPolyR ℤ r` atom. -/
def ofSortedList (r : ℕ) (xs : List ℕ) (c : ℤ) : ExtPolyR ℤ r :=
  if h : xs.length = r ∧ isStrictSorted xs = true then
    have hnd : xs.Nodup := ((isStrictSorted_iff_pairwise xs).mp h.2).imp (fun hlt => ne_of_lt hlt)
    Finsupp.single ⟨xs.toFinset, by rw [List.toFinset_card_of_nodup hnd, h.1]⟩ c
  else 0

/-- Interpret a sparse list `List (List ℕ × ℤ)` as an element of `ExtPolyR ℤ r`. -/
def evalSparse (r : ℕ) (vec : List (List ℕ × ℤ)) : ExtPolyR ℤ r :=
  vec.foldl (fun acc term => acc + ofSortedList r term.1 term.2) 0

private lemma evalSparse_foldl_shift (r : ℕ) (vec : List (List ℕ × ℤ)) (init : ExtPolyR ℤ r) :
    vec.foldl (fun acc term => acc + ofSortedList r term.1 term.2) init =
      init + evalSparse r vec := by
  induction vec generalizing init with
  | nil => simp [evalSparse]
  | cons t ts ih =>
    simp only [List.foldl_cons, evalSparse, zero_add]
    rw [ih (init + ofSortedList r t.1 t.2), ih (ofSortedList r t.1 t.2), add_assoc]

private lemma evalSparse_cons (r : ℕ) (t : List ℕ × ℤ) (ts : List (List ℕ × ℤ)) :
    evalSparse r (t :: ts) = ofSortedList r t.1 t.2 + evalSparse r ts := by
  unfold evalSparse
  simp only [List.foldl_cons, zero_add]
  exact evalSparse_foldl_shift r ts (ofSortedList r t.1 t.2)

private lemma ofSortedList_zero (r : ℕ) (k : List ℕ) : ofSortedList r k 0 = 0 := by
  unfold ofSortedList; split_ifs <;> simp

private lemma ofSortedList_add (r : ℕ) (k : List ℕ) (a b : ℤ) :
    ofSortedList r k a + ofSortedList r k b = ofSortedList r k (a + b) := by
  unfold ofSortedList; split_ifs with h
  · rw [Finsupp.single_add]
  · simp

private lemma evalSparse_addSparseTerm (r : ℕ) (k : List ℕ) (v : ℤ) (acc : List (List ℕ × ℤ)) :
    evalSparse r (addSparseTerm k v acc) = ofSortedList r k v + evalSparse r acc := by
  induction acc with
  | nil =>
    simp only [addSparseTerm, evalSparse, List.foldl_nil, add_zero]
    split_ifs with hv
    · subst hv; simp [ofSortedList_zero]
    · simp
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [addSparseTerm]
    split_ifs with hk hs hlt hv
    · subst hk; rw [evalSparse_cons, ← add_assoc, ofSortedList_add, hs, ofSortedList_zero, zero_add]
    · subst hk; rw [evalSparse_cons, evalSparse_cons, ← add_assoc, ofSortedList_add]
    · subst hv; rw [ofSortedList_zero, zero_add]
    · rw [evalSparse_cons]
    · rw [evalSparse_cons, evalSparse_cons, ih, add_left_comm]

private lemma insertSortedWithSign_spec (m : ℕ) (ys : List ℕ) (sgn : ℤ)
    (hsort : ys.Pairwise (· < ·)) :
    match insertSortedWithSign m ys sgn with
    | none => m ∈ ys
    | some (zs, sgn') =>
      m ∉ ys ∧ zs.Pairwise (· < ·) ∧ zs.length = ys.length + 1 ∧
      zs.toFinset = insert m ys.toFinset ∧
      sgn' = sgn * (-1 : ℤ) ^ (ys.toFinset.filter (· < m)).card := by
  induction ys generalizing sgn with
  | nil =>
    simp [insertSortedWithSign]
  | cons y ys ih =>
    have hpw := List.pairwise_cons.mp hsort
    simp only [insertSortedWithSign]
    by_cases hmy : m < y
    · rw [if_pos hmy]
      have hm_not : m ∉ y :: ys := by
        simp only [List.mem_cons, not_or]; exact ⟨ne_of_lt hmy, fun h => not_lt_of_gt (hpw.1 m h) hmy⟩
      have hflt : ((y :: ys).toFinset.filter (· < m)) = ∅ := by
        ext u; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, Finset.notMem_empty, iff_false, not_and, not_lt]
        rintro (rfl | hu); exact le_of_lt hmy; exact le_of_lt (lt_trans hmy (hpw.1 u hu))
      refine ⟨hm_not, List.pairwise_cons.mpr ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hzs; exact hmy; exact lt_trans hmy (hpw.1 z hzs), hsort⟩,
        rfl, by simp, by rw [hflt]; simp⟩
    · rw [if_neg hmy]
      by_cases hmeq : m = y
      · rw [if_pos hmeq]; simp [hmeq]
      · rw [if_neg hmeq]
        have hym : y < m := lt_of_le_of_ne (not_lt.mp hmy) (Ne.symm hmeq)
        have hih := ih (-sgn) hpw.2
        cases hrec : insertSortedWithSign m ys (-sgn) with
        | none =>
          rw [hrec] at hih; exact List.mem_cons_of_mem y hih
        | some pair =>
          rcases pair with ⟨zs, sgn'⟩
          rw [hrec] at hih
          obtain ⟨hnot, hpw_z, hlen_z, hfin_z, hsgn'⟩ := hih
          have hy_not_ys : y ∉ ys := fun h => lt_irrefl y (hpw.1 y h)
          have hflt : ((y :: ys).toFinset.filter (· < m)) = insert y (ys.toFinset.filter (· < m)) := by
            ext u; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hu, hlt⟩; exact Or.inl rfl; exact Or.inr ⟨hu, hlt⟩
            · rintro (rfl | ⟨hu, hlt⟩); exact ⟨Or.inl rfl, hym⟩; exact ⟨Or.inr hu, hlt⟩
          have hy_not_flt : y ∉ ys.toFinset.filter (· < m) := fun h => hy_not_ys (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
          refine ⟨by simp [hmeq, hnot], List.pairwise_cons.mpr ⟨fun z hz => ?_, hpw_z⟩,
            by simp [hlen_z], by rw [List.toFinset_cons, hfin_z, Finset.insert_comm, List.toFinset_cons], ?_⟩
          · have hz' : z ∈ insert m ys.toFinset := hfin_z ▸ List.mem_toFinset.mpr hz
            rcases Finset.mem_insert.mp hz' with rfl | hzs
            · exact hym
            · exact hpw.1 z (List.mem_toFinset.mp hzs)
          · rw [hsgn', hflt, Finset.card_insert_of_notMem hy_not_flt, pow_succ]; ring

/-- Soundness of `evalTtildeAtom`: for a strictly sorted list `xs` of length `p ≥ 1`,
`evalSparse (p + 1) (evalTtildeAtom p xs c acc) = evalSparse (p + 1) acc + TtildeR (R := ℤ) p (ofSortedList p xs c)`. -/
private lemma evalTtildeAtom_sound {p : ℕ} (hp : 1 ≤ p) (xs : List ℕ) (c : ℤ)
    (hlen : xs.length = p) (hsort : isStrictSorted xs = true) (acc : List (List ℕ × ℤ)) :
    evalSparse (p + 1) (evalTtildeAtom p xs c acc) =
      evalSparse (p + 1) acc + TtildeR (R := ℤ) p (ofSortedList p xs c) := by
  have hpw : xs.Pairwise (· < ·) := (isStrictSorted_iff_pairwise xs).mp hsort
  have hnd : xs.Nodup := hpw.imp (fun hlt => ne_of_lt hlt)
  let S : SubNat p := ⟨xs.toFinset, by rw [List.toFinset_card_of_nodup hnd, hlen]⟩
  have hof : ofSortedList p xs c = Finsupp.single S c := by
    unfold ofSortedList; rw [dif_pos ⟨hlen, hsort⟩]
  rw [hof, TtildeR_single]
  -- Prove by induction on `l : List (List ℕ × ℕ)` how `foldl` sums over `shiftChoices xs`!
  have hfold : ∀ (l : List (List ℕ × ℕ)) (init : List (List ℕ × ℤ)),
      evalSparse (p + 1) (l.foldl (fun a pair =>
        let ys := pair.1; let k := pair.2
        if k < p && isStrictSorted ys then
          match insertSortedWithSign (p - 1 - k) ys 1 with
          | none => a
          | some (zs, sgn) => addSparseTerm zs (c * ((-1 : ℤ) ^ k * ((p - k : ℕ) : ℤ) * sgn)) a
        else a) init) =
      evalSparse (p + 1) init +
        (l.map fun pair =>
          let ys := pair.1; let k := pair.2
          if k < p && isStrictSorted ys then
            match insertSortedWithSign (p - 1 - k) ys 1 with
            | none => (0 : ExtPolyR ℤ (p + 1))
            | some (zs, sgn) => ofSortedList (p + 1) zs (c * ((-1 : ℤ) ^ k * ((p - k : ℕ) : ℤ) * sgn))
          else 0).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons pair rest ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      split_ifs with hc
      · cases hrec : insertSortedWithSign (p - 1 - pair.2) pair.1 1 with
        | none => simp
        | some pr => rw [evalSparse_addSparseTerm]; abel
      · simp
  unfold evalTtildeAtom
  rw [hfold]; congr 1
  -- Show `(shiftChoices xs).map f |>.sum = c • TtildeBasis p S` by matching `shiftChoices xs` bijectively with `S.1.powerset`!
  -- Specifically, prove for any strictly sorted list `l` that `shiftChoices l` is in 1-1 correspondence with `l.toFinset.powerset`!
  have hchoices : ∀ (l : List ℕ), l.Pairwise (· < ·) →
      ∃ (e : Fin (shiftChoices l).length ≃ l.toFinset.powerset),
        ∀ idx : Fin (shiftChoices l).length,
          let pair := (shiftChoices l).get idx
          let A := (e idx).1
          pair.2 = A.card ∧ pair.1.length = l.length ∧
          pair.1.toFinset = l.toFinset.image (fun x => if x ∈ A then x + 1 else x) ∧
          (isStrictSorted pair.1 = true ↔ pair.1.toFinset.card = l.length) := by
    intro l; induction l with
    | nil =>
      intro _
      refine ⟨{ toFun := fun _ => ⟨∅, by simp⟩
                invFun := fun _ => ⟨0, by simp [shiftChoices]⟩
                left_inv := fun i => Fin.ext (by dsimp only; have : i.1 < 1 := i.2; omega)
                right_inv := fun A => Subtype.ext (by dsimp only; exact (Finset.subset_empty.mp (Finset.mem_powerset.mp A.2)).symm) },
        fun idx => by
          have hi : idx.1 = 0 := by have : idx.1 < 1 := idx.2; omega
          simp [shiftChoices, isStrictSorted]⟩
    | cons x rest ih =>
      intro hpw_l
      have hpw_r := List.pairwise_cons.mp hpw_l
      have hx_not : x ∉ rest.toFinset := fun h => lt_irrefl x (hpw_r.1 x (List.mem_toFinset.mp h))
      obtain ⟨eR, heR⟩ := ih hpw_r.2
      -- `shiftChoices (x :: rest)` has length `2 * (shiftChoices rest).length`:
      -- first half keeps `x` (`A ⊆ rest.toFinset`), second half shifts `x ↦ x + 1` (`insert x A`)!
      let m := (shiftChoices rest).length
      have hlen_sc : (shiftChoices (x :: rest)).length = m + m := by
        simp [shiftChoices, m]
      let toPow : Fin (shiftChoices (x :: rest)).length → (x :: rest).toFinset.powerset := fun idx =>
        if h : idx.1 < m then
          ⟨(eR ⟨idx.1, h⟩).1, Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp (eR ⟨idx.1, h⟩).2)
            (by rw [List.toFinset_cons]; exact Finset.subset_insert _ _))⟩
        else
          ⟨insert x (eR ⟨idx.1 - m, by omega⟩).1, Finset.mem_powerset.mpr (by
            rw [List.toFinset_cons]
            exact Finset.insert_subset_insert x (Finset.mem_powerset.mp (eR ⟨idx.1 - m, by omega⟩).2))⟩
      have hto_bij : Function.Bijective toPow := by
        refine ⟨?_, ?_⟩
        · intro i j hij
          have hval := congrArg Subtype.val hij
          by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
          · simp only [toPow, dif_pos hi, dif_pos hj] at hval
            have := congrArg Fin.val (eR.injective (Subtype.ext hval)); exact Fin.ext this
          · simp only [toPow, dif_pos hi, dif_neg hj] at hval
            have hxA : x ∈ (eR ⟨i.1, hi⟩).1 := by rw [hval]; exact Finset.mem_insert_self _ _
            exact absurd (Finset.mem_powerset.mp (eR ⟨i.1, hi⟩).2 hxA) hx_not
          · simp only [toPow, dif_neg hi, dif_pos hj] at hval
            have hxA : x ∈ (eR ⟨j.1, hj⟩).1 := by rw [← hval]; exact Finset.mem_insert_self _ _
            exact absurd (Finset.mem_powerset.mp (eR ⟨j.1, hj⟩).2 hxA) hx_not
          · simp only [toPow, dif_neg hi, dif_neg hj] at hval
            have hx1 : x ∉ (eR ⟨i.1 - m, by omega⟩).1 := fun h => hx_not (Finset.mem_powerset.mp (eR _).2 h)
            have hx2 : x ∉ (eR ⟨j.1 - m, by omega⟩).1 := fun h => hx_not (Finset.mem_powerset.mp (eR _).2 h)
            have h1 := congrArg (fun s => s.erase x) hval
            dsimp only at h1
            rw [Finset.erase_insert hx1, Finset.erase_insert hx2] at h1
            have := congrArg Fin.val (eR.injective (Subtype.ext h1)); dsimp at this; exact Fin.ext (by omega)
        · rintro ⟨A, hA⟩
          by_cases hxA : x ∈ A
          · have hsub : A.erase x ⊆ rest.toFinset := fun u hu => by
              have hu1 := Finset.mem_powerset.mp hA (Finset.mem_of_mem_erase hu)
              rw [List.toFinset_cons] at hu1
              exact (Finset.mem_insert.mp hu1).resolve_left (Finset.ne_of_mem_erase hu)
            let k := eR.symm ⟨A.erase x, Finset.mem_powerset.mpr hsub⟩
            refine ⟨⟨m + k.1, by omega⟩, Subtype.ext ?_⟩
            simp only [toPow, dif_neg (by omega : ¬ m + k.1 < m), show m + k.1 - m = k.1 by omega, Fin.eta]
            change insert x (eR (eR.symm ⟨A.erase x, Finset.mem_powerset.mpr hsub⟩)).1 = A
            rw [Equiv.apply_symm_apply, Finset.insert_erase hxA]
          · have hsub : A ⊆ rest.toFinset := fun u hu => by
              have hu1 := Finset.mem_powerset.mp hA hu
              rw [List.toFinset_cons] at hu1
              exact (Finset.mem_insert.mp hu1).resolve_left (fun h => hxA (h ▸ hu))
            let k := eR.symm ⟨A, Finset.mem_powerset.mpr hsub⟩
            refine ⟨⟨k.1, by omega⟩, Subtype.ext ?_⟩
            simp only [toPow, Fin.eta]
            rw [dif_pos k.2]
            exact congrArg Subtype.val (eR.apply_symm_apply ⟨A, Finset.mem_powerset.mpr hsub⟩)
      refine ⟨Equiv.ofBijective toPow hto_bij, fun idx => ?_⟩
      -- Helper: every element of `pair.1` in `shiftChoices rest` is `≥ x + 1` (since all elements of `rest` are `> x`)!
      have hgt_x : ∀ (q : List ℕ × ℕ) (hq : q ∈ shiftChoices rest) (u : ℕ), u ∈ q.1 → x < u := by
        intro q hq u hu
        have hmem_img : ∀ (l0 : List ℕ) (q0 : List ℕ × ℕ), q0 ∈ shiftChoices l0 → ∀ w ∈ q0.1, ∃ y ∈ l0, w = y ∨ w = y + 1 := by
          intro l0; induction l0 with
          | nil => intro q0 hq0 w hw; simp [shiftChoices] at hq0; subst hq0; simp at hw
          | cons a as iha =>
            intro q0 hq0 w hw
            simp only [shiftChoices, List.mem_append, List.mem_map] at hq0
            rcases hq0 with ⟨p0, hp0, rfl⟩ | ⟨p0, hp0, rfl⟩
            · rcases List.mem_cons.mp hw with hwa | hw'
              · exact ⟨a, by simp, Or.inl hwa⟩
              · obtain ⟨y, hy, h⟩ := iha p0 hp0 w hw'; exact ⟨y, List.mem_cons_of_mem a hy, h⟩
            · rcases List.mem_cons.mp hw with hwa | hw'
              · exact ⟨a, by simp, Or.inr hwa⟩
              · obtain ⟨y, hy, h⟩ := iha p0 hp0 w hw'; exact ⟨y, List.mem_cons_of_mem a hy, h⟩
        obtain ⟨y, hy, hwy⟩ := hmem_img rest q hq u hu
        rcases hwy with huy | huy
        · rw [huy]; exact hpw_r.1 y hy
        · rw [huy]; exact lt_trans (hpw_r.1 y hy) (Nat.lt_succ_self y)
      by_cases hlt : idx.1 < m
      · have hget : (shiftChoices (x :: rest)).get idx =
            (x :: ((shiftChoices rest).get ⟨idx.1, hlt⟩).1, ((shiftChoices rest).get ⟨idx.1, hlt⟩).2) := by
          simp only [shiftChoices]
          rw [List.get_eq_getElem, List.getElem_append_left (by simp [m, hlt]), List.getElem_map]
          rfl
        have hr := heR ⟨idx.1, hlt⟩
        have hA_eq : (Equiv.ofBijective toPow hto_bij idx).1 = (eR ⟨idx.1, hlt⟩).1 := by simp [toPow, hlt]
        rw [hget, hA_eq]
        have hx_notA : x ∉ (eR ⟨idx.1, hlt⟩).1 := fun h => hx_not (Finset.mem_powerset.mp (eR _).2 h)
        have hx_not_ys : x ∉ ((shiftChoices rest).get ⟨idx.1, hlt⟩).1 := fun h =>
          lt_irrefl x (hgt_x _ (List.get_mem _ _) x h)
        refine ⟨hr.1, by rw [List.length_cons, List.length_cons, hr.2.1], ?_, ?_⟩
        · rw [List.toFinset_cons, hr.2.2.1, List.toFinset_cons, Finset.image_insert, if_neg hx_notA]
        · rw [isStrictSorted_iff_pairwise, List.pairwise_cons, ← isStrictSorted_iff_pairwise, hr.2.2.2,
            List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using hx_not_ys), List.length_cons]
          exact ⟨fun ⟨_, hcard⟩ => by omega, fun hcard => ⟨fun u hu => hgt_x _ (List.get_mem _ _) u hu, by omega⟩⟩
      · have hsub : idx.1 - m < m := by omega
        have hget : (shiftChoices (x :: rest)).get idx =
            ((x + 1) :: ((shiftChoices rest).get ⟨idx.1 - m, hsub⟩).1, ((shiftChoices rest).get ⟨idx.1 - m, hsub⟩).2 + 1) := by
          simp only [shiftChoices]
          rw [List.get_eq_getElem, List.getElem_append_right (by simp; omega), List.getElem_map]
          simp only [List.length_map]; rfl
        have hr := heR ⟨idx.1 - m, hsub⟩
        have hA_eq : (Equiv.ofBijective toPow hto_bij idx).1 = insert x (eR ⟨idx.1 - m, hsub⟩).1 := by simp [toPow, hlt]
        rw [hget, hA_eq]
        have hx_notA : x ∉ (eR ⟨idx.1 - m, hsub⟩).1 := fun h => hx_not (Finset.mem_powerset.mp (eR _).2 h)
        have hge_x1 : ∀ u ∈ ((shiftChoices rest).get ⟨idx.1 - m, hsub⟩).1, x + 1 ≤ u := fun u hu =>
          Nat.succ_le_of_lt (hgt_x _ (List.get_mem _ _) u hu)
        refine ⟨by rw [Finset.card_insert_of_notMem hx_notA, hr.1], by rw [List.length_cons, List.length_cons, hr.2.1], ?_, ?_⟩
        · rw [List.toFinset_cons, hr.2.2.1, List.toFinset_cons, Finset.image_insert, if_pos (Finset.mem_insert_self _ _)]
          congr 1; refine Finset.image_congr fun u hu => ?_
          have hux : u ≠ x := fun h => hx_not (h ▸ hu)
          simp [hux]
        · rw [isStrictSorted_iff_pairwise, List.pairwise_cons, ← isStrictSorted_iff_pairwise, hr.2.2.2,
            List.toFinset_cons, List.length_cons]
          constructor
          · rintro ⟨hgt1, hcard⟩
            have hnot1 : x + 1 ∉ ((shiftChoices rest).get ⟨idx.1 - m, hsub⟩).1.toFinset := fun h =>
              lt_irrefl (x + 1) (hgt1 (x + 1) (List.mem_toFinset.mp h))
            rw [Finset.card_insert_of_notMem hnot1, hcard]
          · intro hcard
            have hle_c : ((shiftChoices rest).get ⟨idx.1 - m, hsub⟩).1.toFinset.card ≤ rest.length := by
              rw [← hr.2.1]; exact List.toFinset_card_le _
            have hnot1 : x + 1 ∉ ((shiftChoices rest).get ⟨idx.1 - m, hsub⟩).1.toFinset := by
              intro hmem; rw [Finset.insert_eq_of_mem hmem] at hcard; omega
            rw [Finset.card_insert_of_notMem hnot1] at hcard
            refine ⟨fun u hu => lt_of_le_of_ne (hge_x1 u hu) fun heq => hnot1 (List.mem_toFinset.mpr (heq ▸ hu)), by omega⟩
  obtain ⟨eC, heC⟩ := hchoices xs hpw
  -- Rewrite the list sum over `shiftChoices xs` as a Finset sum over `Fin (shiftChoices xs).length`, then reindex by `eC` to `S.1.powerset`!
  have hlist_map_sum : ∀ (f : (List ℕ × ℕ) → ExtPolyR ℤ (p + 1)) (l : List (List ℕ × ℕ)),
      (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
    intro f l; induction l with
    | nil => simp
    | cons a as ih => rw [List.map_cons, List.sum_cons, ih]; simp only [List.length_cons]; rw [Fin.sum_univ_succ]; rfl
  rw [hlist_map_sum, TtildeBasis, if_neg (by omega : p ≠ 0), Finset.smul_sum, Finset.sum_filter,
    ← Finset.sum_coe_sort S.1.powerset]
  refine Fintype.sum_equiv eC _ _ fun idx => ?_
  symm
  dsimp only
  have hspec := heC idx
  set pair := (shiftChoices xs).get idx
  set A := (eC idx).1
  obtain ⟨hA_card, hlen_y, hfin_y, hsort_iff⟩ := hspec
  rw [← hA_card]
  by_cases hlt : pair.2 < p
  · rw [if_pos hlt]
    unfold shiftSubset; dsimp only
    have himg_eq : S.1.image (fun x => if x ∈ A then x + 1 else x) = pair.1.toFinset := hfin_y.symm
    by_cases hcard : (S.1.image (fun x => if x ∈ A then x + 1 else x)).card = p
    · have hs : isStrictSorted pair.1 = true := hsort_iff.mpr (by rw [← himg_eq, hcard, hlen])
      rw [dif_pos hcard, show (decide (pair.2 < p) && isStrictSorted pair.1) = true by simp [hlt, hs], if_pos rfl]
      dsimp only
      have hpw_y : pair.1.Pairwise (· < ·) := (isStrictSorted_iff_pairwise pair.1).mp hs
      have hins := insertSortedWithSign_spec (p - 1 - pair.2) pair.1 1 hpw_y
      cases hrec : insertSortedWithSign (p - 1 - pair.2) pair.1 1 with
      | none =>
        rw [hrec] at hins
        have hmem : p - 1 - pair.2 ∈ S.1.image (fun x => if x ∈ A then x + 1 else x) := by
          rw [himg_eq]; exact List.mem_toFinset.mpr hins
        unfold wedgeMonoBasis; rw [dif_neg (not_not.mpr hmem), smul_zero, smul_zero]
      | some pr =>
        rcases pr with ⟨zs, sgn⟩
        rw [hrec] at hins
        obtain ⟨hnot, hpw_z, hlen_z, hfin_z, hsgn⟩ := hins
        have hnot' : p - 1 - pair.2 ∉ S.1.image (fun x => if x ∈ A then x + 1 else x) := by
          rw [himg_eq]; exact fun h => hnot (List.mem_toFinset.mp h)
        have hs_z : isStrictSorted zs = true := (isStrictSorted_iff_pairwise zs).mpr hpw_z
        have hlen_z' : zs.length = p + 1 := by omega
        dsimp only
        unfold ofSortedList; rw [dif_pos ⟨hlen_z', hs_z⟩]
        unfold wedgeMonoBasis
        dsimp only
        rw [dif_pos hnot', smul_smul, smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one, hsgn, one_mul]
        congr 1
        · apply Subtype.ext; dsimp only; rw [hfin_z, himg_eq]
        · rw [himg_eq]; ring
    · have hns : isStrictSorted pair.1 = false := Bool.eq_false_iff.mpr fun h => hcard (by rw [himg_eq, hsort_iff.mp h, hlen])
      rw [dif_neg hcard, show (decide (pair.2 < p) && isStrictSorted pair.1) = false by simp [hns], if_neg Bool.false_ne_true]
      dsimp only
      rw [smul_zero, smul_zero]
  · rw [if_neg hlt, show (decide (pair.2 < p) && isStrictSorted pair.1) = false by simp [hlt], if_neg Bool.false_ne_true]

/-- Soundness of `evalTtildeSparse`: if `checkSparseDeg p d vec = true` and `evalTtildeSparse p vec = []`,
then `evalSparse p vec` is homogeneous of degree `d` and lies in `ker (TtildeR (R := ℤ) p)`! -/
lemma evalTtildeSparse_sound {p d : ℕ} (hp : 1 ≤ p) (vec : List (List ℕ × ℤ))
    (hchk : checkSparseDeg p d vec = true) (hzero : evalTtildeSparse p vec = []) :
    (∀ S ∈ (evalSparse p vec).support, degSubNat S = d) ∧
    TtildeR (R := ℤ) p (evalSparse p vec) = 0 := by
  have hall : ∀ t ∈ vec, t.1.length = p ∧ isStrictSorted t.1 = true ∧ t.1.sum - p * (p - 1) / 2 = d := by
    intro t ht
    have h1 := List.all_eq_true.mp hchk t ht
    simpa [Bool.and_eq_true, and_assoc] using h1
  have hdeg_all : ∀ (l : List (List ℕ × ℤ)),
      (∀ t ∈ l, t.1.length = p ∧ isStrictSorted t.1 = true ∧ t.1.sum - p * (p - 1) / 2 = d) →
      ∀ S ∈ (evalSparse p l).support, degSubNat S = d := by
    intro l hl
    induction l with
    | nil => intro S hS; simp [evalSparse] at hS
    | cons t ts ih =>
      intro S hS
      rw [evalSparse_cons] at hS
      rcases Finset.mem_union.mp (Finsupp.support_add hS) with h1 | h2
      · obtain ⟨hlen, hsort, hsum⟩ := hl t (by simp)
        unfold ofSortedList at h1; rw [dif_pos ⟨hlen, hsort⟩] at h1
        have hEq := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
        have hnd : t.1.Nodup := ((isStrictSorted_iff_pairwise t.1).mp hsort).imp (fun hlt => ne_of_lt hlt)
        rw [hEq]; simp only [degSubNat, List.sum_toFinset _ hnd, List.map_id', hsum]
      · exact ih (fun u hu => hl u (List.mem_cons_of_mem t hu)) S h2
  have hker_fold : ∀ (l : List (List ℕ × ℤ)) (acc : List (List ℕ × ℤ)),
      (∀ t ∈ l, t.1.length = p ∧ isStrictSorted t.1 = true ∧ t.1.sum - p * (p - 1) / 2 = d) →
      evalSparse (p + 1) (l.foldl (fun a term => evalTtildeAtom p term.1 term.2 a) acc) =
        evalSparse (p + 1) acc + TtildeR (R := ℤ) p (evalSparse p l) := by
    intro l; induction l with
    | nil => intro acc _; simp [evalSparse]
    | cons t ts ih =>
      intro acc hl
      obtain ⟨hlen, hsort, _⟩ := hl t (by simp)
      simp only [List.foldl_cons, evalSparse_cons, map_add]
      rw [ih _ (fun u hu => hl u (List.mem_cons_of_mem t hu)), evalTtildeAtom_sound hp t.1 t.2 hlen hsort acc, add_assoc]
  refine ⟨hdeg_all vec hall, ?_⟩
  have h1 := hker_fold vec [] hall
  change evalSparse (p + 1) (evalTtildeSparse p vec) = evalSparse (p + 1) [] + TtildeR (R := ℤ) p (evalSparse p vec) at h1
  rw [hzero] at h1; simpa [evalSparse] using h1.symm

/-- Exact evaluation of `evalSparse p vec` at a strictly sorted target list `key` of length `p`. -/
lemma evalSparse_apply_sorted {p : ℕ} (vec : List (List ℕ × ℤ))
    (hchk : ∀ t ∈ vec, t.1.length = p ∧ isStrictSorted t.1 = true)
    (key : List ℕ) (_hk_len : key.length = p) (hk_sort : isStrictSorted key = true)
    (S : SubNat p) (hS : S.1 = key.toFinset) :
    evalSparse p vec S = sparseCoeff vec key := by
  have hpw_k : key.Pairwise (· < ·) := (isStrictSorted_iff_pairwise key).mp hk_sort
  have hstep : ∀ (l : List (List ℕ × ℤ)) (acc : ℤ),
      (∀ t ∈ l, t.1.length = p ∧ isStrictSorted t.1 = true) →
      l.foldl (fun a term => if term.1 = key then a + term.2 else a) acc = acc + evalSparse p l S := by
    intro l; induction l with
    | nil => intro acc _; simp [evalSparse]
    | cons t ts ih =>
      intro acc hl
      obtain ⟨hlen, hsort⟩ := hl t (by simp)
      simp only [List.foldl_cons, evalSparse_cons, Finsupp.add_apply]
      rw [ih _ (fun u hu => hl u (List.mem_cons_of_mem t hu))]
      unfold ofSortedList; rw [dif_pos ⟨hlen, hsort⟩]; dsimp only
      have hpw_t : t.1.Pairwise (· < ·) := (isStrictSorted_iff_pairwise t.1).mp hsort
      -- Two strictly sorted lists have the same `toFinset` iff they are equal!
      have heq_iff : t.1.toFinset = key.toFinset ↔ t.1 = key := by
        constructor
        · intro hfin
          have hmem : ∀ x, x ∈ t.1 ↔ x ∈ key := fun x => by
            simpa only [List.mem_toFinset] using Finset.ext_iff.mp hfin x
          -- Induction on strictly increasing lists with identical elements!
          have hlist_eq : ∀ (A B : List ℕ), A.Pairwise (· < ·) → B.Pairwise (· < ·) → (∀ x, x ∈ A ↔ x ∈ B) → A = B := by
            intro A; induction A with
            | nil => intro B _ _ hiff; cases B with | nil => rfl | cons b _ => exact absurd ((hiff b).mpr (by simp)) (by simp)
            | cons a as iha =>
              intro B hA hB hiff; cases B with
              | nil => exact absurd ((hiff a).mp (by simp)) (by simp)
              | cons b bs =>
                have hA' := List.pairwise_cons.mp hA; have hB' := List.pairwise_cons.mp hB
                have hab : a = b := by
                  rcases List.mem_cons.mp ((hiff a).mp (by simp)) with rfl | habs
                  · rfl
                  · rcases List.mem_cons.mp ((hiff b).mpr (by simp)) with rfl | hbas
                    · rfl
                    · exfalso; exact lt_asymm (hA'.1 b hbas) (hB'.1 a habs)
                subst hab; congr 1
                refine iha bs hA'.2 hB'.2 fun x => ?_
                constructor
                · intro hx; exact (List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem a hx))).resolve_left (ne_of_lt (hA'.1 x hx)).symm
                · intro hx; exact (List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem a hx))).resolve_left (ne_of_lt (hB'.1 x hx)).symm
          exact hlist_eq t.1 key hpw_t hpw_k hmem
        · intro h; rw [h]
      by_cases htk : t.1 = key
      · rw [if_pos htk]
        have hSubEq : (⟨t.1.toFinset, by rw [List.toFinset_card_of_nodup (hpw_t.imp fun h => ne_of_lt h), hlen]⟩ : SubNat p) = S :=
          Subtype.ext ((heq_iff.mpr htk).trans hS.symm)
        rw [hSubEq, Finsupp.single_eq_same, add_assoc]
      · rw [if_neg htk]
        have hSubNe : (⟨t.1.toFinset, by rw [List.toFinset_card_of_nodup (hpw_t.imp fun h => ne_of_lt h), hlen]⟩ : SubNat p) ≠ S := fun h =>
          htk (heq_iff.mp ((congrArg Subtype.val h).trans hS))
        rw [Finsupp.single_eq_of_ne hSubNe.symm, zero_add]
  have := hstep vec 0 hchk
  simpa [sparseCoeff] using this.symm

/-! ### Exact MacMahon `q`-Catalan Polynomials and Native Lean Kernel Closure for `p ∈ {1, 2, 3, 4}` -/

private lemma qCatalan_one : qCatalan 1 = 1 := by
  simp only [qCatalan, qBinom_pascal_bot, qBinom_zero_right, qBinom_self,
    qBinom_gt_zero (by omega : 0 < 1), qBinom_gt_zero (by omega : 0 < 2)]
  ring

private lemma qCatalan_two : qCatalan 2 = 1 + Polynomial.X ^ 2 := by
  simp only [qCatalan, qBinom_pascal_bot, qBinom_zero_right, qBinom_self,
    qBinom_gt_zero (by omega : 0 < 1), qBinom_gt_zero (by omega : 0 < 2),
    qBinom_gt_zero (by omega : 0 < 3)]
  ring

private lemma qCatalan_three :
    qCatalan 3 = 1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 6 := by
  have h21 : qBinom 2 1 = 1 + Polynomial.X := by
    rw [qBinom_pascal_bot, qBinom_zero_right, qBinom_self]; ring
  have h31 : qBinom 3 1 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [qBinom_pascal_bot, qBinom_zero_right, h21]; ring
  have h32 : qBinom 3 2 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [qBinom_pascal_bot, h21, qBinom_self]; ring
  have h41 : qBinom 4 1 = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    rw [qBinom_pascal_bot, qBinom_zero_right, h31]; ring
  have h42 : qBinom 4 2 = 1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [qBinom_pascal_bot, h31, h32]; ring
  have h43 : qBinom 4 3 = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    rw [qBinom_pascal_bot, h32, qBinom_self]; ring
  have h52 : qBinom 5 2 = qBinom 4 1 + Polynomial.X ^ 2 * qBinom 4 2 := qBinom_pascal_bot 4 1
  have h53 : qBinom 5 3 = qBinom 4 2 + Polynomial.X ^ 3 * qBinom 4 3 := qBinom_pascal_bot 4 2
  have h54 : qBinom 5 4 = qBinom 4 3 + Polynomial.X ^ 4 * qBinom 4 4 := qBinom_pascal_bot 4 3
  have h63 : qBinom 6 3 = qBinom 5 2 + Polynomial.X ^ 3 * qBinom 5 3 := qBinom_pascal_bot 5 2
  have h64 : qBinom 6 4 = qBinom 5 3 + Polynomial.X ^ 4 * qBinom 5 4 := qBinom_pascal_bot 5 3
  rw [qCatalan, h63, h64, h52, h53, h54, h41, h42, h43, qBinom_self]
  ring

private lemma qCatalan_four :
    qCatalan 4 = 1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 +
      Polynomial.X ^ 5 + 2 * Polynomial.X ^ 6 + Polynomial.X ^ 7 + 2 * Polynomial.X ^ 8 +
      Polynomial.X ^ 9 + Polynomial.X ^ 10 + Polynomial.X ^ 12 := by
  have h21 : qBinom 2 1 = 1 + Polynomial.X := by rw [qBinom_pascal_bot, qBinom_zero_right, qBinom_self]; ring
  have h31 : qBinom 3 1 = 1 + Polynomial.X + Polynomial.X ^ 2 := by rw [qBinom_pascal_bot, qBinom_zero_right, h21]; ring
  have h32 : qBinom 3 2 = 1 + Polynomial.X + Polynomial.X ^ 2 := by rw [qBinom_pascal_bot, h21, qBinom_self]; ring
  have h41 : qBinom 4 1 = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by rw [qBinom_pascal_bot, qBinom_zero_right, h31]; ring
  have h42 : qBinom 4 2 = 1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by rw [qBinom_pascal_bot, h31, h32]; ring
  have h43 : qBinom 4 3 = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by rw [qBinom_pascal_bot, h32, qBinom_self]; ring
  have h51 : qBinom 5 1 = qBinom 4 0 + Polynomial.X ^ 1 * qBinom 4 1 := qBinom_pascal_bot 4 0
  have h52 : qBinom 5 2 = qBinom 4 1 + Polynomial.X ^ 2 * qBinom 4 2 := qBinom_pascal_bot 4 1
  have h53 : qBinom 5 3 = qBinom 4 2 + Polynomial.X ^ 3 * qBinom 4 3 := qBinom_pascal_bot 4 2
  have h54 : qBinom 5 4 = qBinom 4 3 + Polynomial.X ^ 4 * qBinom 4 4 := qBinom_pascal_bot 4 3
  have h62 : qBinom 6 2 = qBinom 5 1 + Polynomial.X ^ 2 * qBinom 5 2 := qBinom_pascal_bot 5 1
  have h63 : qBinom 6 3 = qBinom 5 2 + Polynomial.X ^ 3 * qBinom 5 3 := qBinom_pascal_bot 5 2
  have h64 : qBinom 6 4 = qBinom 5 3 + Polynomial.X ^ 4 * qBinom 5 4 := qBinom_pascal_bot 5 3
  have h65 : qBinom 6 5 = qBinom 5 4 + Polynomial.X ^ 5 * qBinom 5 5 := qBinom_pascal_bot 5 4
  have h73 : qBinom 7 3 = qBinom 6 2 + Polynomial.X ^ 3 * qBinom 6 3 := qBinom_pascal_bot 6 2
  have h74 : qBinom 7 4 = qBinom 6 3 + Polynomial.X ^ 4 * qBinom 6 4 := qBinom_pascal_bot 6 3
  have h75 : qBinom 7 5 = qBinom 6 4 + Polynomial.X ^ 5 * qBinom 6 5 := qBinom_pascal_bot 6 4
  have h84 : qBinom 8 4 = qBinom 7 3 + Polynomial.X ^ 4 * qBinom 7 4 := qBinom_pascal_bot 7 3
  have h85 : qBinom 8 5 = qBinom 7 4 + Polynomial.X ^ 5 * qBinom 7 5 := qBinom_pascal_bot 7 4
  rw [qCatalan, h84, h85, h73, h74, h75, h62, h63, h64, h65, h51, h52, h53, h54,
    h41, h42, h43, qBinom_zero_right, qBinom_self, qBinom_self]
  ring

/-- Native Lean kernel exact integer certificate vectors for `p = 1` (`C_1 = 1`). -/
def certP1_d0 : List (List ℕ × ℤ) := [([0], 1)]

/-- Native Lean kernel exact integer certificate vectors for `p = 2` (`C_2 = 2`). -/
def certP2_d0 : List (List ℕ × ℤ) := [([0, 1], 1)]
def certP2_d2 : List (List ℕ × ℤ) := [([0, 3], -1), ([1, 2], 3)]

/-- Native Lean kernel exact integer certificate vectors for `p = 3` (`C_3 = 5`). -/
def certP3_d0 : List (List ℕ × ℤ) := [([0, 1, 2], 1)]
def certP3_d2 : List (List ℕ × ℤ) := [([0, 1, 4], -1), ([0, 2, 3], 2)]
def certP3_d3 : List (List ℕ × ℤ) := [([0, 1, 5], 1), ([0, 2, 4], -2), ([1, 2, 3], 6)]
def certP3_d4 : List (List ℕ × ℤ) := [([0, 1, 6], 1), ([0, 2, 5], -2), ([0, 3, 4], 1), ([1, 2, 4], 3)]
def certP3_d6 : List (List ℕ × ℤ) := [([0, 3, 6], -1), ([1, 2, 6], 3), ([0, 4, 5], 3), ([1, 3, 5], -6), ([2, 3, 4], 15)]

/-- Native Lean kernel exact integer certificate vectors for `p = 4` (`C_4 = 14`). -/
def certP4_d0  : List (List ℕ × ℤ) := [([0, 1, 2, 3], 1)]
def certP4_d2  : List (List ℕ × ℤ) := [([0, 1, 2, 5], -3), ([0, 1, 3, 4], 5)]
def certP4_d3  : List (List ℕ × ℤ) := [([0, 1, 2, 6], 3), ([0, 1, 3, 5], -5), ([0, 2, 3, 4], 10)]
def certP4_d4a : List (List ℕ × ℤ) := [([0, 1, 2, 7], 3), ([0, 1, 3, 6], -5), ([0, 1, 4, 5], 3), ([0, 2, 3, 5], 4)]
def certP4_d4b : List (List ℕ × ℤ) := [([0, 1, 2, 7], 3), ([0, 1, 3, 6], -5), ([0, 1, 4, 5], 5), ([1, 2, 3, 4], 20)]
def certP4_d5  : List (List ℕ × ℤ) := [([0, 1, 2, 8], -3), ([0, 1, 3, 7], 5), ([0, 1, 4, 6], -1), ([0, 2, 3, 6], -8), ([0, 2, 4, 5], 2), ([1, 2, 3, 5], 14)]
def certP4_d6a : List (List ℕ × ℤ) := [([0, 1, 2, 9], -9), ([0, 1, 3, 8], 15), ([0, 1, 4, 7], -5), ([0, 2, 3, 7], -20), ([0, 1, 5, 6], 3), ([0, 2, 4, 6], 4), ([1, 2, 3, 6], 28)]
def certP4_d6b : List (List ℕ × ℤ) := [([0, 1, 2, 9], -3), ([0, 1, 3, 8], 5), ([0, 1, 4, 7], 3), ([0, 2, 3, 7], -16), ([0, 1, 5, 6], -13), ([0, 2, 4, 6], 20), ([0, 3, 4, 5], -42), ([1, 2, 4, 5], 14)]
def certP4_d7  : List (List ℕ × ℤ) := [([0, 1, 4, 8], 1), ([0, 2, 3, 8], -2), ([0, 1, 5, 7], -2), ([0, 2, 4, 7], 2), ([1, 2, 3, 7], 4), ([0, 2, 5, 6], 4), ([0, 3, 4, 6], -6), ([1, 2, 4, 6], -8), ([1, 3, 4, 5], 18)]
def certP4_d8a : List (List ℕ × ℤ) := [([0, 1, 4, 9], 5), ([0, 2, 3, 9], -10), ([0, 1, 5, 8], -11), ([0, 2, 4, 8], 12), ([1, 2, 3, 8], 14), ([0, 1, 6, 7], 8), ([0, 2, 5, 7], 6), ([0, 3, 4, 7], -28), ([1, 2, 4, 7], -14), ([0, 3, 5, 6], 14), ([1, 2, 5, 6], -28), ([1, 3, 4, 6], 42)]
def certP4_d8b : List (List ℕ × ℤ) := [([0, 1, 4, 9], 3), ([0, 2, 3, 9], -6), ([0, 1, 5, 8], -8), ([0, 2, 4, 8], 10), ([0, 1, 6, 7], 9), ([0, 2, 5, 7], -2), ([0, 3, 4, 7], -21), ([1, 2, 4, 7], 7), ([0, 3, 5, 6], 21), ([1, 2, 5, 6], -21), ([2, 3, 4, 5], 63)]
def certP4_d9  : List (List ℕ × ℤ) := [([0, 1, 5, 9], -1), ([0, 2, 4, 9], 2), ([1, 2, 3, 9], -6), ([0, 1, 6, 8], 2), ([0, 2, 5, 8], -2), ([0, 3, 4, 8], -4), ([1, 2, 4, 8], 8), ([0, 2, 6, 7], -4), ([0, 3, 5, 7], 8), ([1, 2, 5, 7], 2), ([1, 3, 4, 7], -12), ([0, 4, 5, 6], -6), ([1, 3, 5, 6], -6), ([2, 3, 4, 6], 24)]
def certP4_d10 : List (List ℕ × ℤ) := [([0, 1, 6, 9], -1), ([0, 2, 5, 9], 2), ([0, 3, 4, 9], -1), ([1, 2, 4, 9], -3), ([0, 1, 7, 8], 3), ([0, 2, 6, 8], -4), ([0, 3, 5, 8], -1), ([1, 2, 5, 8], 5), ([1, 3, 4, 8], 6), ([0, 3, 6, 7], 8), ([0, 4, 5, 7], -3), ([1, 3, 5, 7], -12), ([2, 3, 4, 7], -6), ([1, 4, 5, 6], 9), ([2, 3, 5, 6], 18)]
def certP4_d12 : List (List ℕ × ℤ) := [([0, 3, 6, 9], 1), ([1, 2, 6, 9], -3), ([0, 4, 5, 9], -3), ([1, 3, 5, 9], 6), ([2, 3, 4, 9], -15), ([0, 3, 7, 8], -3), ([1, 2, 7, 8], 9), ([0, 4, 6, 8], 6), ([1, 3, 6, 8], -12), ([1, 4, 5, 8], -9), ([2, 3, 5, 8], 27), ([0, 5, 6, 7], -15), ([1, 4, 6, 7], 27), ([2, 3, 6, 7], -6), ([2, 4, 5, 7], -45), ([3, 4, 5, 6], 105)]

/-- Helper: verify a `1 × 1` pivot minor from `evalSparse` via `decide`! -/
private lemma det_one_sparse {p : ℕ} (d : ℕ) (vec : List (List ℕ × ℤ))
    (hchk : checkSparseDeg p d vec = true)
    (col : SubFin (2 * p + 1) p) (key : List ℕ)
    (hk_len : key.length = p) (hk_sort : isStrictSorted key = true)
    (hcol : col.1.map Fin.valEmbedding = key.toFinset)
    (hnz : sparseCoeff vec key ≠ 0) :
    (Matrix.of fun (_ _ : Fin 1) =>
      evalSparse p vec ⟨col.1.map Fin.valEmbedding, by rw [Finset.card_map, col.2]⟩).det ≠ 0 := by
  rw [Matrix.det_fin_one]
  simp only [Matrix.of_apply]
  have h1 : ∀ t ∈ vec, t.1.length = p ∧ isStrictSorted t.1 = true := fun t ht => by
    have := List.all_eq_true.mp hchk t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  rw [evalSparse_apply_sorted vec h1 key hk_len hk_sort _ hcol]
  exact hnz

/-- Helper: verify a `2 × 2` pivot minor from `evalSparse` via `decide`! -/
private lemma det_two_sparse {p : ℕ} (d : ℕ) (v0 v1 : List (List ℕ × ℤ))
    (hchk0 : checkSparseDeg p d v0 = true) (hchk1 : checkSparseDeg p d v1 = true)
    (c0 c1 : SubFin (2 * p + 1) p) (k0 k1 : List ℕ)
    (hk0_len : k0.length = p) (hk0_sort : isStrictSorted k0 = true)
    (hk1_len : k1.length = p) (hk1_sort : isStrictSorted k1 = true)
    (hc0 : c0.1.map Fin.valEmbedding = k0.toFinset)
    (hc1 : c1.1.map Fin.valEmbedding = k1.toFinset)
    (hdet : sparseCoeff v0 k0 * sparseCoeff v1 k1 - sparseCoeff v1 k0 * sparseCoeff v0 k1 ≠ 0) :
    (Matrix.of fun (i j : Fin 2) =>
      (if j = 0 then evalSparse p v0 else evalSparse p v1)
        ⟨(if i = 0 then c0 else c1).1.map Fin.valEmbedding,
          by rw [Finset.card_map, (if i = 0 then c0 else c1).2]⟩).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  have h0 : ∀ t ∈ v0, t.1.length = p ∧ isStrictSorted t.1 = true := fun t ht => by
    have := List.all_eq_true.mp hchk0 t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  have h1 : ∀ t ∈ v1, t.1.length = p ∧ isStrictSorted t.1 = true := fun t ht => by
    have := List.all_eq_true.mp hchk1 t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  rw [evalSparse_apply_sorted v0 h0 k0 hk0_len hk0_sort _ hc0,
      evalSparse_apply_sorted v1 h1 k1 hk1_len hk1_sort _ hc1,
      evalSparse_apply_sorted v1 h1 k0 hk0_len hk0_sort _ hc0,
      evalSparse_apply_sorted v0 h0 k1 hk1_len hk1_sort _ hc1]
  exact hdet

/-- **Theorem 3.13(1) for `p = 1` (`C_1 = 1`): Native unconditional Lean kernel closure.** -/
theorem theorem_3_13_part1_p1 :
    Module.finrank ℂ (LinearMap.ker (Ttilde 1)) = catalan 1 ∧
    (∀ d : ℕ, ((Module.finrank ℂ (LinearMap.ker (TtildeDeg 1 d (by omega))) : ℕ) : ℤ) = (qCatalan 1).coeff d) ∧
    (∀ d : ℕ, 1 * (1 - 1) < d → LinearMap.ker (TtildeDeg 1 d (by omega)) = ⊥) ∧
    Function.Injective ((extProj (Polynomial.X ^ 3) 3 1).comp (LinearMap.ker (Ttilde 1)).subtype) ∧
    (∀ α : Fin 3 → ℂ, Function.Injective α →
      catalan 1 ≤ Module.finrank ℂ (LinearMap.ker (logDerivMat false 3 1 α).mulVecLin)) ∧
    (∃ P : MvPolynomial (Fin 3) ℂ, P ≠ 0 ∧
      ∀ α : Fin 3 → ℂ, Function.Injective α → MvPolynomial.eval α P ≠ 0 →
        Module.finrank ℂ (LinearMap.ker (logDerivMat false 3 1 α).mulVecLin) = catalan 1) := by
  let c : ℕ → ℕ := fun d => match d with | 0 => 1 | _ => 0
  have hc : ∀ d, (c d : ℤ) = (qCatalan 1).coeff d := fun d => by
    rw [qCatalan_one]; cases d <;> simp [c, Polynomial.coeff_one]
  have h0 := evalTtildeSparse_sound (p := 1) (d := 0) (by omega) certP1_d0 (by decide) (by decide)
  let v : ∀ d, d ≤ 1 * (1 - 1) → Fin (c d) → ExtPolyR ℤ 1 := fun d _ j =>
    match d, j with
    | 0, _ => evalSparse 1 certP1_d0
    | _ + 1, j => Fin.elim0 j
  let cols : ∀ d, d ≤ 1 * (1 - 1) → Fin (c d) → SubFin 3 1 := fun d _ j =>
    match d, j with
    | 0, _ => ⟨{0}, by decide⟩
    | _ + 1, j => Fin.elim0 j
  exact global_closure_from_Z_certs (p := 1) (by omega) c hc v
    (fun d hd j S hS => by
      rcases d with _ | d'
      · exact h0.1 S hS
      · omega)
    (fun d hd j => by
      rcases d with _ | d'
      · exact h0.2
      · omega)
    cols
    (fun d hd => by
      rcases d with _ | d'
      · exact det_one_sparse 0 certP1_d0 (by decide) ⟨{0}, by decide⟩ [0] rfl rfl (by decide) (by decide)
      · omega)

/-- **Theorem 3.13(1) for `p = 2` (`C_2 = 2`): Native unconditional Lean kernel closure.** -/
theorem theorem_3_13_part1_p2 :
    Module.finrank ℂ (LinearMap.ker (Ttilde 2)) = catalan 2 ∧
    (∀ d : ℕ, ((Module.finrank ℂ (LinearMap.ker (TtildeDeg 2 d (by omega))) : ℕ) : ℤ) = (qCatalan 2).coeff d) ∧
    (∀ d : ℕ, 2 * (2 - 1) < d → LinearMap.ker (TtildeDeg 2 d (by omega)) = ⊥) ∧
    Function.Injective ((extProj (Polynomial.X ^ 5) 5 2).comp (LinearMap.ker (Ttilde 2)).subtype) ∧
    (∀ α : Fin 5 → ℂ, Function.Injective α →
      catalan 2 ≤ Module.finrank ℂ (LinearMap.ker (logDerivMat false 5 2 α).mulVecLin)) ∧
    (∃ P : MvPolynomial (Fin 5) ℂ, P ≠ 0 ∧
      ∀ α : Fin 5 → ℂ, Function.Injective α → MvPolynomial.eval α P ≠ 0 →
        Module.finrank ℂ (LinearMap.ker (logDerivMat false 5 2 α).mulVecLin) = catalan 2) := by
  let c : ℕ → ℕ := fun d => match d with | 0 => 1 | 2 => 1 | _ => 0
  have hc : ∀ d, (c d : ℤ) = (qCatalan 2).coeff d := fun d => by
    rw [qCatalan_two]; rcases d with _ | _ | _ | d' <;> simp [c, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have h0 := evalTtildeSparse_sound (p := 2) (d := 0) (by omega) certP2_d0 (by decide) (by decide)
  have h2 := evalTtildeSparse_sound (p := 2) (d := 2) (by omega) certP2_d2 (by decide) (by decide)
  let v : ∀ d, d ≤ 2 * (2 - 1) → Fin (c d) → ExtPolyR ℤ 2 := fun d _ j =>
    match d, j with
    | 0, _ => evalSparse 2 certP2_d0
    | 2, _ => evalSparse 2 certP2_d2
    | 1, j => Fin.elim0 j
    | _ + 3, j => Fin.elim0 j
  let cols : ∀ d, d ≤ 2 * (2 - 1) → Fin (c d) → SubFin 5 2 := fun d _ j =>
    match d, j with
    | 0, _ => ⟨{0, 1}, by decide⟩
    | 2, _ => ⟨{1, 2}, by decide⟩
    | 1, j => Fin.elim0 j
    | _ + 3, j => Fin.elim0 j
  exact global_closure_from_Z_certs (p := 2) (by omega) c hc v
    (fun d hd j S hS => by
      rcases d with _ | _ | _ | d'
      · exact h0.1 S hS
      · exact Fin.elim0 j
      · exact h2.1 S hS
      · omega)
    (fun d hd j => by
      rcases d with _ | _ | _ | d'
      · exact h0.2
      · exact Fin.elim0 j
      · exact h2.2
      · omega)
    cols
    (fun d hd => by
      rcases d with _ | _ | _ | d'
      · exact det_one_sparse 0 certP2_d0 (by decide) ⟨{0, 1}, by decide⟩ [0, 1] rfl rfl (by decide) (by decide)
      · simp [c]
      · exact det_one_sparse 2 certP2_d2 (by decide) ⟨{1, 2}, by decide⟩ [1, 2] rfl rfl (by decide) (by decide)
      · omega)

/-- **Theorem 3.13(1) for `p = 3` (`C_3 = 5`): Native unconditional Lean kernel closure.** -/
theorem theorem_3_13_part1_p3 :
    Module.finrank ℂ (LinearMap.ker (Ttilde 3)) = catalan 3 ∧
    (∀ d : ℕ, ((Module.finrank ℂ (LinearMap.ker (TtildeDeg 3 d (by omega))) : ℕ) : ℤ) = (qCatalan 3).coeff d) ∧
    (∀ d : ℕ, 3 * (3 - 1) < d → LinearMap.ker (TtildeDeg 3 d (by omega)) = ⊥) ∧
    Function.Injective ((extProj (Polynomial.X ^ 7) 7 3).comp (LinearMap.ker (Ttilde 3)).subtype) ∧
    (∀ α : Fin 7 → ℂ, Function.Injective α →
      catalan 3 ≤ Module.finrank ℂ (LinearMap.ker (logDerivMat false 7 3 α).mulVecLin)) ∧
    (∃ P : MvPolynomial (Fin 7) ℂ, P ≠ 0 ∧
      ∀ α : Fin 7 → ℂ, Function.Injective α → MvPolynomial.eval α P ≠ 0 →
        Module.finrank ℂ (LinearMap.ker (logDerivMat false 7 3 α).mulVecLin) = catalan 3) := by
  let c : ℕ → ℕ := fun d => match d with | 0 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 6 => 1 | _ => 0
  have hc : ∀ d, (c d : ℤ) = (qCatalan 3).coeff d := fun d => by
    rw [qCatalan_three]
    rcases d with _ | _ | _ | _ | _ | _ | _ | d' <;> simp [c, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have h0 := evalTtildeSparse_sound (p := 3) (d := 0) (by omega) certP3_d0 (by decide) (by decide)
  have h2 := evalTtildeSparse_sound (p := 3) (d := 2) (by omega) certP3_d2 (by decide) (by decide)
  have h3 := evalTtildeSparse_sound (p := 3) (d := 3) (by omega) certP3_d3 (by decide) (by decide)
  have h4 := evalTtildeSparse_sound (p := 3) (d := 4) (by omega) certP3_d4 (by decide) (by decide)
  have h6 := evalTtildeSparse_sound (p := 3) (d := 6) (by omega) certP3_d6 (by decide) (by decide)
  let v : ∀ d, d ≤ 3 * (3 - 1) → Fin (c d) → ExtPolyR ℤ 3 := fun d _ j =>
    match d, j with
    | 0, _ => evalSparse 3 certP3_d0
    | 2, _ => evalSparse 3 certP3_d2
    | 3, _ => evalSparse 3 certP3_d3
    | 4, _ => evalSparse 3 certP3_d4
    | 6, _ => evalSparse 3 certP3_d6
    | 1, j => Fin.elim0 j
    | 5, j => Fin.elim0 j
    | _ + 7, j => Fin.elim0 j
  let cols : ∀ d, d ≤ 3 * (3 - 1) → Fin (c d) → SubFin 7 3 := fun d _ j =>
    match d, j with
    | 0, _ => ⟨{0, 1, 2}, by decide⟩
    | 2, _ => ⟨{0, 2, 3}, by decide⟩
    | 3, _ => ⟨{1, 2, 3}, by decide⟩
    | 4, _ => ⟨{1, 2, 4}, by decide⟩
    | 6, _ => ⟨{2, 3, 4}, by decide⟩
    | 1, j => Fin.elim0 j
    | 5, j => Fin.elim0 j
    | _ + 7, j => Fin.elim0 j
  exact global_closure_from_Z_certs (p := 3) (by omega) c hc v
    (fun d hd j S hS => by
      rcases d with _ | _ | _ | _ | _ | _ | _ | d'
      · exact h0.1 S hS
      · exact Fin.elim0 j
      · exact h2.1 S hS
      · exact h3.1 S hS
      · exact h4.1 S hS
      · exact Fin.elim0 j
      · exact h6.1 S hS
      · omega)
    (fun d hd j => by
      rcases d with _ | _ | _ | _ | _ | _ | _ | d'
      · exact h0.2
      · exact Fin.elim0 j
      · exact h2.2
      · exact h3.2
      · exact h4.2
      · exact Fin.elim0 j
      · exact h6.2
      · omega)
    cols
    (fun d hd => by
      rcases d with _ | _ | _ | _ | _ | _ | _ | d'
      · exact det_one_sparse 0 certP3_d0 (by decide) ⟨{0, 1, 2}, by decide⟩ [0, 1, 2] rfl rfl (by decide) (by decide)
      · simp [c]
      · exact det_one_sparse 2 certP3_d2 (by decide) ⟨{0, 2, 3}, by decide⟩ [0, 2, 3] rfl rfl (by decide) (by decide)
      · exact det_one_sparse 3 certP3_d3 (by decide) ⟨{1, 2, 3}, by decide⟩ [1, 2, 3] rfl rfl (by decide) (by decide)
      · exact det_one_sparse 4 certP3_d4 (by decide) ⟨{1, 2, 4}, by decide⟩ [1, 2, 4] rfl rfl (by decide) (by decide)
      · simp [c]
      · exact det_one_sparse 6 certP3_d6 (by decide) ⟨{2, 3, 4}, by decide⟩ [2, 3, 4] rfl rfl (by decide) (by decide)
      · omega)

set_option maxRecDepth 2048 in
private lemma certP4_d0_ok  : (∀ S ∈ (evalSparse 4 certP4_d0).support,  degSubNat S = 0)  ∧ TtildeR (R := ℤ) 4 (evalSparse 4 certP4_d0)  = 0 := evalTtildeSparse_sound (by omega) certP4_d0  (by decide) (by decide)
set_option maxRecDepth 2048 in
private lemma certP4_d2_ok  : (∀ S ∈ (evalSparse 4 certP4_d2).support,  degSubNat S = 2)  ∧ TtildeR (R := ℤ) 4 (evalSparse 4 certP4_d2)  = 0 := evalTtildeSparse_sound (by omega) certP4_d2  (by decide) (by decide)
set_option maxRecDepth 2048 in
private lemma certP4_d3_ok  : (∀ S ∈ (evalSparse 4 certP4_d3).support,  degSubNat S = 3)  ∧ TtildeR (R := ℤ) 4 (evalSparse 4 certP4_d3)  = 0 := evalTtildeSparse_sound (by omega) certP4_d3  (by decide) (by decide)
set_option maxRecDepth 2048 in
private lemma certP4_d4a_ok : (∀ S ∈ (evalSparse 4 certP4_d4a).support, degSubNat S = 4)  ∧ TtildeR (R := ℤ) 4 (evalSparse 4 certP4_d4a) = 0 := evalTtildeSparse_sound (by omega) certP4_d4a (by decide) (by decide)
set_option maxRecDepth 2048 in
private lemma certP4_d4b_ok : (∀ S ∈ (evalSparse 4 certP4_d4b).support, degSubNat S = 4)  ∧ TtildeR (R := ℤ) 4 (evalSparse 4 certP4_d4b) = 0 := evalTtildeSparse_sound (by omega) certP4_d4b (by decide) (by decide)
set_option maxRecDepth 2048 in
private lemma certP4_d5_ok  : (∀ S ∈ (evalSparse 4 certP4_d5).support,  degSubNat S = 5)  ∧ TtildeR (R := ℤ) 4 (evalSparse 4 certP4_d5)  = 0 := evalTtildeSparse_sound (by omega) certP4_d5  (by decide) (by decide)
set_option maxRecDepth 2048 in
private lemma certP4_d6a_ok : (∀ S ∈ (evalSparse 4 certP4_d6a).support, degSubNat S = 6)  ∧ TtildeR (R := ℤ) 4 (evalSparse 4 certP4_d6a) = 0 := evalTtildeSparse_sound (by omega) certP4_d6a (by decide) (by decide)
set_option maxRecDepth 2048 in
private lemma certP4_d6b_ok : (∀ S ∈ (evalSparse 4 certP4_d6b).support, degSubNat S = 6)  ∧ TtildeR (R := ℤ) 4 (evalSparse 4 certP4_d6b) = 0 := evalTtildeSparse_sound (by omega) certP4_d6b (by decide) (by decide)
set_option maxRecDepth 2048 in
private lemma certP4_d7_ok  : (∀ S ∈ (evalSparse 4 certP4_d7).support,  degSubNat S = 7)  ∧ TtildeR (R := ℤ) 4 (evalSparse 4 certP4_d7)  = 0 := evalTtildeSparse_sound (by omega) certP4_d7  (by decide) (by decide)
set_option maxRecDepth 2048 in
private lemma certP4_d8a_ok : (∀ S ∈ (evalSparse 4 certP4_d8a).support, degSubNat S = 8)  ∧ TtildeR (R := ℤ) 4 (evalSparse 4 certP4_d8a) = 0 := evalTtildeSparse_sound (by omega) certP4_d8a (by decide) (by decide)
set_option maxRecDepth 2048 in
private lemma certP4_d8b_ok : (∀ S ∈ (evalSparse 4 certP4_d8b).support, degSubNat S = 8)  ∧ TtildeR (R := ℤ) 4 (evalSparse 4 certP4_d8b) = 0 := evalTtildeSparse_sound (by omega) certP4_d8b (by decide) (by decide)
set_option maxRecDepth 2048 in
private lemma certP4_d9_ok  : (∀ S ∈ (evalSparse 4 certP4_d9).support,  degSubNat S = 9)  ∧ TtildeR (R := ℤ) 4 (evalSparse 4 certP4_d9)  = 0 := evalTtildeSparse_sound (by omega) certP4_d9  (by decide) (by decide)
set_option maxRecDepth 2048 in
private lemma certP4_d10_ok : (∀ S ∈ (evalSparse 4 certP4_d10).support, degSubNat S = 10) ∧ TtildeR (R := ℤ) 4 (evalSparse 4 certP4_d10) = 0 := evalTtildeSparse_sound (by omega) certP4_d10 (by decide) (by decide)
set_option maxRecDepth 2048 in
private lemma certP4_d12_ok : (∀ S ∈ (evalSparse 4 certP4_d12).support, degSubNat S = 12) ∧ TtildeR (R := ℤ) 4 (evalSparse 4 certP4_d12) = 0 := evalTtildeSparse_sound (by omega) certP4_d12 (by decide) (by decide)

/-- **Theorem 3.13(1) for `p = 4` (`C_4 = 14`): Native unconditional Lean kernel closure.** -/
theorem theorem_3_13_part1_p4 :
    Module.finrank ℂ (LinearMap.ker (Ttilde 4)) = catalan 4 ∧
    (∀ d : ℕ, ((Module.finrank ℂ (LinearMap.ker (TtildeDeg 4 d (by omega))) : ℕ) : ℤ) = (qCatalan 4).coeff d) ∧
    (∀ d : ℕ, 4 * (4 - 1) < d → LinearMap.ker (TtildeDeg 4 d (by omega)) = ⊥) ∧
    Function.Injective ((extProj (Polynomial.X ^ 9) 9 4).comp (LinearMap.ker (Ttilde 4)).subtype) ∧
    (∀ α : Fin 9 → ℂ, Function.Injective α →
      catalan 4 ≤ Module.finrank ℂ (LinearMap.ker (logDerivMat false 9 4 α).mulVecLin)) ∧
    (∃ P : MvPolynomial (Fin 9) ℂ, P ≠ 0 ∧
      ∀ α : Fin 9 → ℂ, Function.Injective α → MvPolynomial.eval α P ≠ 0 →
        Module.finrank ℂ (LinearMap.ker (logDerivMat false 9 4 α).mulVecLin) = catalan 4) := by
  let c : ℕ → ℕ := fun d => match d with
    | 0 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 1 | 6 => 2 | 7 => 1 | 8 => 2 | 9 => 1 | 10 => 1 | 12 => 1 | _ => 0
  have hc : ∀ d, (c d : ℤ) = (qCatalan 4).coeff d := fun d => by
    rw [qCatalan_four]
    rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d' <;> simp [c, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have h0  := certP4_d0_ok
  have h2  := certP4_d2_ok
  have h3  := certP4_d3_ok
  have h4a := certP4_d4a_ok
  have h4b := certP4_d4b_ok
  have h5  := certP4_d5_ok
  have h6a := certP4_d6a_ok
  have h6b := certP4_d6b_ok
  have h7  := certP4_d7_ok
  have h8a := certP4_d8a_ok
  have h8b := certP4_d8b_ok
  have h9  := certP4_d9_ok
  have h10 := certP4_d10_ok
  have h12 := certP4_d12_ok
  let v : ∀ d, d ≤ 4 * (4 - 1) → Fin (c d) → ExtPolyR ℤ 4 := fun d _ j =>
    match d, j with
    | 0,  _ => evalSparse 4 certP4_d0
    | 2,  _ => evalSparse 4 certP4_d2
    | 3,  _ => evalSparse 4 certP4_d3
    | 4,  j => if j = 0 then evalSparse 4 certP4_d4a else evalSparse 4 certP4_d4b
    | 5,  _ => evalSparse 4 certP4_d5
    | 6,  j => if j = 0 then evalSparse 4 certP4_d6a else evalSparse 4 certP4_d6b
    | 7,  _ => evalSparse 4 certP4_d7
    | 8,  j => if j = 0 then evalSparse 4 certP4_d8a else evalSparse 4 certP4_d8b
    | 9,  _ => evalSparse 4 certP4_d9
    | 10, _ => evalSparse 4 certP4_d10
    | 12, _ => evalSparse 4 certP4_d12
    | 1,  j => Fin.elim0 j
    | 11, j => Fin.elim0 j
    | _ + 13, j => Fin.elim0 j
  let cols : ∀ d, d ≤ 4 * (4 - 1) → Fin (c d) → SubFin 9 4 := fun d _ j =>
    match d, j with
    | 0,  _ => ⟨{0, 1, 2, 3}, by decide⟩
    | 2,  _ => ⟨{0, 1, 3, 4}, by decide⟩
    | 3,  _ => ⟨{0, 2, 3, 4}, by decide⟩
    | 4,  j => if j = 0 then ⟨{0, 2, 3, 5}, by decide⟩ else ⟨{1, 2, 3, 4}, by decide⟩
    | 5,  _ => ⟨{1, 2, 3, 5}, by decide⟩
    | 6,  j => if j = 0 then ⟨{1, 2, 3, 6}, by decide⟩ else ⟨{1, 2, 4, 5}, by decide⟩
    | 7,  _ => ⟨{1, 3, 4, 5}, by decide⟩
    | 8,  j => if j = 0 then ⟨{1, 3, 4, 6}, by decide⟩ else ⟨{2, 3, 4, 5}, by decide⟩
    | 9,  _ => ⟨{2, 3, 4, 6}, by decide⟩
    | 10, _ => ⟨{2, 3, 5, 6}, by decide⟩
    | 12, _ => ⟨{3, 4, 5, 6}, by decide⟩
    | 1,  j => Fin.elim0 j
    | 11, j => Fin.elim0 j
    | _ + 13, j => Fin.elim0 j
  exact global_closure_from_Z_certs (p := 4) (by omega) c hc v
    (fun d hd j S hS => by
      rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d'
      · exact h0.1 S hS
      · exact Fin.elim0 j
      · exact h2.1 S hS
      · exact h3.1 S hS
      · by_cases hj : j = 0 <;> simp only [v, hj, ↓reduceIte] at hS
        · exact h4a.1 S hS
        · exact h4b.1 S hS
      · exact h5.1 S hS
      · by_cases hj : j = 0 <;> simp only [v, hj, ↓reduceIte] at hS
        · exact h6a.1 S hS
        · exact h6b.1 S hS
      · exact h7.1 S hS
      · by_cases hj : j = 0 <;> simp only [v, hj, ↓reduceIte] at hS
        · exact h8a.1 S hS
        · exact h8b.1 S hS
      · exact h9.1 S hS
      · exact h10.1 S hS
      · exact Fin.elim0 j
      · exact h12.1 S hS
      · omega)
    (fun d hd j => by
      rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d'
      · exact h0.2
      · exact Fin.elim0 j
      · exact h2.2
      · exact h3.2
      · by_cases hj : j = 0 <;> simp only [v, hj, ↓reduceIte]
        · exact h4a.2
        · exact h4b.2
      · exact h5.2
      · by_cases hj : j = 0 <;> simp only [v, hj, ↓reduceIte]
        · exact h6a.2
        · exact h6b.2
      · exact h7.2
      · by_cases hj : j = 0 <;> simp only [v, hj, ↓reduceIte]
        · exact h8a.2
        · exact h8b.2
      · exact h9.2
      · exact h10.2
      · exact Fin.elim0 j
      · exact h12.2
      · omega)
    cols
    (fun d hd => by
      rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d'
      · exact det_one_sparse 0  certP4_d0  (by decide) ⟨{0, 1, 2, 3}, by decide⟩ [0, 1, 2, 3] rfl rfl (by decide) (by decide)
      · simp [c]
      · exact det_one_sparse 2  certP4_d2  (by decide) ⟨{0, 1, 3, 4}, by decide⟩ [0, 1, 3, 4] rfl rfl (by decide) (by decide)
      · exact det_one_sparse 3  certP4_d3  (by decide) ⟨{0, 2, 3, 4}, by decide⟩ [0, 2, 3, 4] rfl rfl (by decide) (by decide)
      · exact det_two_sparse 4  certP4_d4a certP4_d4b (by decide) (by decide)
          ⟨{0, 2, 3, 5}, by decide⟩ ⟨{1, 2, 3, 4}, by decide⟩ [0, 2, 3, 5] [1, 2, 3, 4] rfl rfl rfl rfl (by decide) (by decide) (by decide)
      · exact det_one_sparse 5  certP4_d5  (by decide) ⟨{1, 2, 3, 5}, by decide⟩ [1, 2, 3, 5] rfl rfl (by decide) (by decide)
      · exact det_two_sparse 6  certP4_d6a certP4_d6b (by decide) (by decide)
          ⟨{1, 2, 3, 6}, by decide⟩ ⟨{1, 2, 4, 5}, by decide⟩ [1, 2, 3, 6] [1, 2, 4, 5] rfl rfl rfl rfl (by decide) (by decide) (by decide)
      · exact det_one_sparse 7  certP4_d7  (by decide) ⟨{1, 3, 4, 5}, by decide⟩ [1, 3, 4, 5] rfl rfl (by decide) (by decide)
      · exact det_two_sparse 8  certP4_d8a certP4_d8b (by decide) (by decide)
          ⟨{1, 3, 4, 6}, by decide⟩ ⟨{2, 3, 4, 5}, by decide⟩ [1, 3, 4, 6] [2, 3, 4, 5] rfl rfl rfl rfl (by decide) (by decide) (by decide)
      · exact det_one_sparse 9  certP4_d9  (by decide) ⟨{2, 3, 4, 6}, by decide⟩ [2, 3, 4, 6] rfl rfl (by decide) (by decide)
      · exact det_one_sparse 10 certP4_d10 (by decide) ⟨{2, 3, 5, 6}, by decide⟩ [2, 3, 5, 6] rfl rfl (by decide) (by decide)
      · simp [c]
      · exact det_one_sparse 12 certP4_d12 (by decide) ⟨{3, 4, 5, 6}, by decide⟩ [3, 4, 5, 6] rfl rfl (by decide) (by decide)
      · omega)

/-- **Theorem 3.13(1) for `p ∈ {5, 6}` (explicit exact-integer certificate interface, ZERO modular assumptions):**
pairs the exact integer kernel vectors and Bareiss integer minors verified deterministically in
`verification/verify_v3_catalan.py` (`v3_catalan_receipt.json`, `C_5 = 42`, `C_6 = 132`) with the
unconditional Lean lifting theorem `global_closure_from_Z_certs`. -/
theorem theorem_3_13_part1_from_certs {p : ℕ} (hp : 1 ≤ p)
    (c : ℕ → ℕ)
    (hc_eq : ∀ d, (c d : ℤ) = (qCatalan p).coeff d)
    (v : ∀ d, d ≤ p * (p - 1) → Fin (c d) → ExtPolyR ℤ p)
    (hdeg : ∀ d (hd : d ≤ p * (p - 1)) (j : Fin (c d)) (S : SubNat p),
      S ∈ (v d hd j).support → degSubNat S = d)
    (hker : ∀ d (hd : d ≤ p * (p - 1)) (j : Fin (c d)),
      TtildeR (R := ℤ) p (v d hd j) = 0)
    (cols : ∀ d, d ≤ p * (p - 1) → Fin (c d) → SubFin (2 * p + 1) p)
    (hdet : ∀ d (hd : d ≤ p * (p - 1)),
      (Matrix.of fun (i j : Fin (c d)) =>
        v d hd j ⟨(cols d hd i).1.map Fin.valEmbedding, by rw [Finset.card_map, (cols d hd i).2]⟩).det ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (Ttilde p)) = catalan p ∧
    (∀ d : ℕ, ((Module.finrank ℂ (LinearMap.ker (TtildeDeg p d hp)) : ℕ) : ℤ) = (qCatalan p).coeff d) ∧
    (∀ d : ℕ, p * (p - 1) < d → LinearMap.ker (TtildeDeg p d hp) = ⊥) ∧
    Function.Injective ((extProj (Polynomial.X ^ (2 * p + 1)) (2 * p + 1) p).comp (LinearMap.ker (Ttilde p)).subtype) ∧
    (∀ α : Fin (2 * p + 1) → ℂ, Function.Injective α →
      catalan p ≤ Module.finrank ℂ (LinearMap.ker (logDerivMat false (2 * p + 1) p α).mulVecLin)) ∧
    (∃ P : MvPolynomial (Fin (2 * p + 1)) ℂ, P ≠ 0 ∧
      ∀ α : Fin (2 * p + 1) → ℂ, Function.Injective α → MvPolynomial.eval α P ≠ 0 →
        Module.finrank ℂ (LinearMap.ker (logDerivMat false (2 * p + 1) p α).mulVecLin) = catalan p) :=
  global_closure_from_Z_certs hp c hc_eq v hdeg hker cols hdet

end

end FlatteningBarriers