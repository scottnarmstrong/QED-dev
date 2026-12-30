/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.GradeTransport
import Mathlib.Data.List.GetD

/-! # Transport of a graded ordinary chart along its stored differential system -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Polynomial Finset QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.GroupV.LegsB.Ratio

noncomputable section

/-- A missing matrix entry contributes zero in the affine chart. -/
private theorem matrixEntry_of_absent (L : LegData) (i : ℕ) :
    ∀ es : List (ℕ × List (List ℤ)),
      (∀ e ∈ es, i ≠ e.1) → matrixEntry L i es = 0
  | [], _ => rfl
  | e :: es, h => by
    have he := h e List.mem_cons_self
    have ht := matrixEntry_of_absent L i es fun u hu => h u (List.mem_cons_of_mem _ hu)
    change (if i = e.1 then chart L (first e.2) else 0) + matrixEntry L i es = 0
    simp [he, ht]

/-- The sorted sparse entries agree with the stored coefficient of the equation. -/
private theorem matrixEntry_chart (L : LegData) (i : ℕ) :
    ∀ (es : List (ℕ × List (List ℤ))) (k : ℕ), incr es k = true →
      matrixEntry L i es = chart L (entL i es)
  | [], _, _ => by
    simp [matrixEntry, entL, chart, pol]
  | e :: es, k, h => by
    have hrest : incr es (e.1 + 1) = true := ((Bool.and_eq_true _ _).mp h).2
    change (if i = e.1 then chart L (first e.2) else 0) + matrixEntry L i es =
      chart L (bif Nat.beq e.1 i then e.2.getD 0 [] else entL i es)
    by_cases hi : i = e.1
    · subst i
      have hz := matrixEntry_of_absent L e.1 es fun u hu hn => by
        have hlt := incr_le hrest u hu
        omega
      simp [hz, first, at'_eq]
    · rw [ite_eq_right hi, matrixEntry_chart L i es (e.1 + 1) hrest, zero_add]
      have hb : Nat.beq e.1 i = false := beq_false_of_ne (Ne.symm hi)
      rw [hb]
      rfl

/-- Evaluating a chart polynomial multiplies the original value by the common scale. -/
private theorem chartValue {L : LegData} {p : List ℤ} (hR : 0 < L.R)
    (hp : p.length ≤ L.D + 1) (t : ℝ) :
    aeval (L.z t) (chart L p) = L.Q ^ L.D * evp p t := by
  have hr : (L.R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  apply aeval_finGeo hp
  unfold LegData.z
  field_simp
  ring

/-- The verified chart transports any solution of its stored system over the whole interval. -/
theorem transport_solution {n cap P a e : ℕ} {L : LegData} {f : ℤ[X]} {F F' : ℤ}
    {S : List Col} {A b : ℕ → ℕ} {G : ℝ → Fin n → ℝ}
    (hQ : 0 < L.Q) (hR : 0 < L.R) (hf : f ≠ 0) (hc : 0 < cap)
    (hfirst : 0 < left L) (hLen : S.length = n) (hInc : incrs S = true)
    (hDegree : ∀ i : Fin n, (eqLead S i).length ≤ L.D + 1)
    (hEntries : ∀ j : Fin n, ∀ u ∈ (S.getD j default).ent,
      u.1 < n ∧ (first u.2).length ≤ L.D + 1)
    (h : RangeOk L (spec L e a F F') f b 0 n S)
    (hG : Solution (fun i : Fin n => evp (eqLead S i)) (fun i j => evp (eqCoef S i j)) G)
    (hB : ∀ t ∈ Set.Ioo (left L) (right L), ∀ j, |G t j| ≤ (A j : ℝ) / cap) :
    |product f (products L S) L.z G (2 ^ P * L.Q ^ L.D) (right L) -
      product f (products L S) L.z G (2 ^ P * L.Q ^ L.D) (left L)| ≤
      2 * (bill b A n : ℝ) / (cap * (2 ^ P * L.Q ^ L.D) * L.Q) := by
  have hPos (t : ℝ) (ht : t ∈ Set.Icc (left L) (right L)) : 0 < t := hfirst.trans_le ht.1
  refine transport_bill P hQ hR hf hc h Set.finite_empty
    (fun t ht => (hG.smooth t (hPos t ht)).differentiableAt.hasDerivAt) ?_
    (fun t ht _ => hB t ht)
  intro t ht _ _
  refine contract_of_system (fun j u hu => (hEntries j u hu).1) fun i => ?_
  have he (j : Fin n) : aeval (L.z t) (matrixEntry L i (S.getD j default).ent) =
      L.Q ^ L.D * evp (eqCoef S i j) t := by
    have hj : (j : ℕ) < S.length := by simpa only [hLen] using j.isLt
    have hm : S.getD j default ∈ S := by
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem _
    rw [matrixEntry_chart _ _ _ 0 (incrs_sound hInc _ hm)]
    apply chartValue hR
    have hsmall : ∀ u ∈ (S.getD j default).ent, (first u.2).length ≤ L.D + 1 :=
      fun u hu => (hEntries j u hu).2
    generalize (S.getD j default).ent = es at hsmall ⊢
    induction es with
    | nil => simp [entL]
    | cons u us ih =>
      change (bif Nat.beq u.1 (i : ℕ) then u.2.getD 0 [] else entL i us).length ≤ L.D + 1
      cases Nat.beq u.1 (i : ℕ) with
      | false => exact ih (fun e he => hsmall e (List.mem_cons_of_mem _ he))
      | true => simpa only [Bool.cond_true, first, at'_eq] using hsmall _ List.mem_cons_self
  simp_rw [he, mul_assoc, ← Finset.mul_sum]
  have hlead : first (S.getD i default).e = eqLead S i := by simp [first, at'_eq, eqLead]
  rw [hlead]
  change aeval (L.z t) (chart L (eqLead S i)) * deriv G t i = _
  rw [chartValue hR (hDegree i), mul_assoc, hG.eqn t (hfirst.trans ht.1) i]

end

end QED.FourLoop.GroupV.LegsGraded.Feed478
