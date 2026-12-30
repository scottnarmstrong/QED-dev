/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.Build478.DivSound
import Mathlib.Tactic.Ring

/-!
# Use of the divided test with a system of order zero

The equation may be supplied as a single contracted identity or obtained from the equations
of the whole system. Multiple entries for the same row are added.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsB.Ratio

open Polynomial Finset QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

variable {L : LegData} {S : List Col} {N : ℕ}

/-- The chart polynomial for the indicated row of a column. -/
def matrixEntry (L : LegData) (i : ℕ) (es : List (ℕ × List (List ℤ))) :=
  (es.map fun e => if i = e.1 then chart L (first e.2) else 0).sum

/-- Split the sum of products according to the row index. -/
theorem split_terms (x : ℝ) : ∀ es, (∀ e ∈ es, e.1 < N) →
    aeval x (terms L es) = ∑ i : Fin N,
      aeval x (L.u i 0 0) * aeval x (matrixEntry L i es)
  | [], _ => by simp [terms, matrixEntry]
  | e :: es, h => by
    obtain ⟨he, ht⟩ := List.forall_mem_cons.mp h
    let j : Fin N := ⟨e.1, he⟩
    have single (i : Fin N) :
        aeval x (L.u i 0 0) * aeval x (if i.val = e.1 then chart L (first e.2) else 0) =
          if i = j then aeval x (L.u e.1 0 0) * aeval x (chart L (first e.2)) else 0 := by
      by_cases h : i = j
      · subst i
        simp [j]
      · have hn : i.val ≠ e.1 := fun h' => h (Fin.ext h')
        simp [h, hn]
    have ih := split_terms x es ht
    simp only [terms, matrixEntry] at ih
    simp only [terms, matrixEntry, List.map_cons, List.sum_cons, map_add, map_mul,
      mul_add, sum_add_distrib, ih, single, sum_ite_eq', mem_univ, ite_true]

/-- Leading products across a full system. -/
def products (L : LegData) (S : List Col) (i : Fin N) := lead L i (S.getD i default)

/-- Sums of matrix products across a full system. -/
def sums (L : LegData) (S : List Col) (i : Fin N) := terms L (S.getD i default).ent

/-- The chart equations imply the contracted identity. -/
theorem contract_of_system {x : ℝ} {G G' : Fin N → ℝ}
    (hs : ∀ j : Fin N, ∀ e ∈ (S.getD j default).ent, e.1 < N)
    (ha : ∀ i : Fin N, aeval x (chart L (first (S.getD i default).e)) * G' i =
      ∑ j : Fin N, aeval x (matrixEntry L i (S.getD j default).ent) * G j) :
    Contract (products L S) (sums L S) x G G' := by
  unfold Contract products lead sums
  simp_rw [map_mul, mul_assoc, ha, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [split_terms x _ (hs j), sum_mul]
  exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

/-- Contracting after the two quotient checks bounds the slope in the original variable.
The normalizing constant of the row is the power of two times the chart denominator. -/
theorem ordinary {s : Spec} {f : ℤ[X]} {z : ℝ → ℝ} {t : ℝ}
    {G : ℝ → Fin N → ℝ} {G' A : Fin N → ℝ} (P : ℕ)
    (hf : f ≠ 0) (hQ : 0 < L.Q) (hR : 0 < (s.R : ℝ)) (hlen : S.length = N)
    (h : ∀ k < S.length, Good s f (lead L k (S.getD k default))
      (terms L (S.getD k default).ent))
    (hz : HasDerivAt z (s.Q / (s.R : ℝ)) t) (hx : |z t| ≤ 1)
    (hn : aeval (z t) f ≠ 0) (hg : HasDerivAt G G' t)
    (ha : Contract (products L S) (sums L S) (z t) (G t) G')
    (hb : ∀ i, |G t i| ≤ A i) :
    ∃ d, HasDerivAt (product f (products L S) z G (2 ^ P * L.Q ^ L.D)) d t ∧
      |d| ≤ (∑ i, s.n * (2 : ℝ) ^ s.e * A i) / (s.R * (2 ^ P * L.Q ^ L.D)) := by
  refine derivative_bound hf hR (by positivity) ?_ hz hx hn hg ha hb
  exact fun i => h i (by rw [hlen]; exact i.isLt)

/-- At a joint where the divisor is nonzero the value can be read from the undivided product. -/
theorem endpoint {f p m : ℤ[X]} {s : Spec} {x : ℝ}
    (hf : f ≠ 0) (h : Good s f p m) (hn : aeval x f ≠ 0) :
    aeval x (quotient f p) = aeval x p / aeval x f := by
  obtain ⟨Z, _, he, _⟩ := h
  rw [quotient_eq hf he, he, map_mul, mul_div_cancel_right₀ _ hn]

end

end QED.FourLoop.GroupV.LegsB.Ratio
