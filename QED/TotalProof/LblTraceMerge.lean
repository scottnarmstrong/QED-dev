/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTraceParts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Soundness of the normal forms and sums of trace products

`term_spec` and `gather_spec`: the normal form of a product of traces and the merged sum have the
same value as the input.
-/

public section

open Matrix
open QED.Algebra.IBPCert (intIsZero eq_zero_of_intIsZero)

namespace QED.TotalProof.Lbl.Tr

variable (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4)

@[simp] theorem tVal_nil : tVal ε A φ [] = 0 := rfl

@[simp] theorem tVal_cons (t : List Word × ℤ) (l : TSum) :
    tVal ε A φ (t :: l) = (t.2 : ℂ) * trP ε A φ t.1 + tVal ε A φ l := by simp [tVal]

@[simp] theorem tVal_append (k l : TSum) :
    tVal ε A φ (k ++ l) = tVal ε A φ k + tVal ε A φ l := by simp [tVal]

/-! ### Comparison -/

theorem eq_of_cmpW : ∀ {v w : Word}, cmpW v w = 1 → v = w
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [cmpW] at h
  | _ :: _, [], h => by simp [cmpW] at h
  | a :: v, b :: w, h => by
    rw [cmpW] at h
    cases h1 : Nat.blt a b
    · cases h2 : Nat.beq a b
      · simp [h1, h2] at h
      · rw [h1, h2] at h
        rw [Nat.eq_of_beq_eq_true h2, eq_of_cmpW h]
    · simp [h1] at h

theorem eq_of_cmpWs : ∀ {v w : List Word}, cmpWs v w = 1 → v = w
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [cmpWs] at h
  | _ :: _, [], h => by simp [cmpWs] at h
  | a :: v, b :: w, h => by
    rw [cmpWs] at h
    split at h
    · rename_i h1
      rw [eq_of_cmpW h1, eq_of_cmpWs h]
    · rename_i h1
      exact absurd h h1

/-! ### Sums -/

theorem tVal_merge : ∀ (n : ℕ) (p q : TSum),
    tVal ε A φ (tMerge n p q) = tVal ε A φ p + tVal ε A φ q
  | 0, p, q => by simp [tMerge]
  | _ + 1, [], q => by simp [tMerge]
  | _ + 1, a :: p, [] => by simp [tMerge]
  | n + 1, a :: p, b :: q => by
    have hadd : ∀ x y : ℤ, Int.add x y = x + y := fun _ _ => rfl
    rw [tMerge]
    split
    · simp only [tVal_cons, tVal_merge n]
      ring
    · rename_i h
      have he := eq_of_cmpWs h
      cases h3 : intIsZero (Int.add a.2 b.2)
      · simp only [Bool.cond_false, tVal_cons, tVal_merge n, hadd, he, Int.cast_add]
        ring
      · have hz := eq_zero_of_intIsZero h3
        rw [hadd] at hz
        have hz' : (a.2 : ℂ) + b.2 = 0 := by exact_mod_cast hz
        simp only [Bool.cond_true, tVal_cons, tVal_merge n, he]
        linear_combination (-trP ε A φ b.1) * hz'
    · simp only [tVal_cons, tVal_merge n]
      ring

private theorem tVal_pairs : ∀ l : List TSum,
    ((tPairs l).map (tVal ε A φ)).sum = (l.map (tVal ε A φ)).sum
  | [] => rfl
  | [_] => rfl
  | p :: q :: l => by simp [tPairs, tVal_merge, tVal_pairs l, add_assoc]

theorem tVal_sum : ∀ (n : ℕ) (l : List TSum),
    tVal ε A φ (tSum n l) = (l.map (tVal ε A φ)).sum
  | 0, l => by
    rw [tSum]
    induction l with
    | nil => rfl
    | cons p l ih => simp [tVal_merge, ih]
  | _ + 1, [] => rfl
  | _ + 1, [p] => by simp [tSum]
  | n + 1, p :: q :: l => by rw [tSum, tVal_sum n, tVal_pairs]

theorem allO_spec {α : Type} : ∀ {l : List (Option α)} {r : List α}, allO l = some r →
    l = r.map some
  | [], r, h => by
    simp only [allO, Option.some.injEq] at h
    rw [← h]
    rfl
  | none :: _, r, h => by simp [allO] at h
  | some a :: l, r, h => by
    rw [allO] at h
    split at h
    · simp at h
    · rename_i s hs
      simp only [Option.some.injEq] at h
      rw [← h, List.map_cons, ← allO_spec hs]

/-- **The merged sum has the value of the sum.** -/
theorem gather_spec {l : List (Option TSum)} {r : TSum} (h : gather l = some r) :
    ∃ rs : List TSum, l = rs.map some ∧
      ∀ ε A φ, tVal ε A φ r = (rs.map (tVal ε A φ)).sum := by
  rw [gather] at h
  split at h
  · simp at h
  · rename_i rs hrs
    simp only [Option.some.injEq] at h
    exact ⟨rs, allO_spec hrs, fun ε A φ => by rw [← h, tVal_sum]⟩

/-! ### Normal form of words -/

theorem trace_adjugate_two (X : M2) : trace X.adjugate = trace X := by
  rw [adjugate_fin_two, trace_fin_two, trace_fin_two]
  exact add_comm _ _

private theorem trace_rotMin (z : ℂ) : ∀ (n : ℕ) (w b : Word),
    trace (wordM ε A φ w) = z → trace (wordM ε A φ b) = z →
      trace (wordM ε A φ (rotMin n w b)) = z
  | 0, _, _, _, hb => by rwa [rotMin]
  | _ + 1, [], _, _, hb => by rwa [rotMin]
  | n + 1, l :: w, b, hw, hb => by
    have hv : trace (wordM ε A φ (w ++ [l])) = z := by
      rw [wordM_append, trace_mul_comm, ← hw, wordM_cons, wordM_cons, wordM_nil, Matrix.mul_one]
    rw [rotMin]
    refine trace_rotMin z n _ _ hv ?_
    split
    · exact hv
    · exact hb

theorem trace_canonW (w : Word) :
    trace (wordM ε A φ (canonW w)) = trace (wordM ε A φ w) := by
  rw [canonW]
  refine trace_rotMin ε A φ _ _ _ _ ?_ (trace_rotMin ε A φ _ _ _ _ rfl rfl)
  rw [wordM_adjOnto, wordM_nil, Matrix.mul_one, trace_adjugate_two]

theorem trP_insW (w : Word) : ∀ ws : List Word,
    trP ε A φ (insW w ws) = trace (wordM ε A φ w) * trP ε A φ ws
  | [] => by simp [insW]
  | v :: ws => by
    rw [insW]
    split
    · rw [trP_cons, trP_insW w ws, trP_cons]
      ring
    · rw [trP_cons]

theorem canonWs_spec : ∀ ws : List Word,
    ((canonWs ws).1 : ℂ) * trP ε A φ (canonWs ws).2 = trP ε A φ ws
  | [] => by simp [canonWs]
  | [] :: ws => by
    have hm : ∀ x y : ℤ, Int.mul x y = x * y := fun _ _ => rfl
    have h2 : trace (1 : M2) = 2 := by simp
    rw [canonWs, trP_cons, wordM_nil, h2, ← canonWs_spec ws]
    simp only [hm, Int.cast_mul, Int.cast_ofNat, mul_assoc]
  | (l :: w) :: ws => by
    rw [canonWs, trP_cons, ← canonWs_spec ws]
    · simp only [trP_insW, trace_canonW]
      ring
    · simp

/-- **The normal form of a term has the same value.** -/
theorem term_spec {o : Option (ℤ × List Word)} {r : TSum} (h : term o = some r) :
    ∃ c ws, o = some (c, ws) ∧ ∀ ε A φ, tVal ε A φ r = (c : ℂ) * trP ε A φ ws := by
  match o, h with
  | some (c, ws), h =>
    have hm : ∀ x y : ℤ, Int.mul x y = x * y := fun _ _ => rfl
    simp only [term, Option.some.injEq] at h
    refine ⟨c, ws, rfl, fun ε A φ => ?_⟩
    rw [← h, tVal_cons, tVal_nil, add_zero, ← canonWs_spec ε A φ ws]
    simp only [hm, Int.cast_mul, mul_assoc]

end QED.TotalProof.Lbl.Tr

end
