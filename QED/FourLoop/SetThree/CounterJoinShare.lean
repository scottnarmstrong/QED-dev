/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.CounterStatement
public import QED.ChainProof.SetECtTotalMain
public import QED.ChainProof.SetESplitMain
import all QED.ChainProof.SetECtTotalMain
import Mathlib.Tactic.LinearCombination

/-!
# The counterterms in the rows of group III

The rows with a marked photon have the counterterms `noLoopRemainder D s`, where `s` is the
level-`1` share. Their levels `0` and `1` are the constants of the theory without closed loops
(`remainder_levels`). The rows with a raised counterterm have the counterterms `withLineShares`
with the shares `metricShares`. If `LevelOneFormula` and `LevelTwoFormula` hold, the longitudinal
parts cancel in them (`share_levels`).
-/

@[expose] public section

open Complex MeasureTheory Set
open QED.WickModel QED.OrderNine QED.ThreeLoopE
open QED.ChainProof.SetECtProj QED.ChainProof.SetEFixed
open QED.ChainPilot.KS (Physical)
open QED.FourLoop.Shares (withLineShares)
open QED.ThreeLoop (noLoopRemainder)

namespace QED.FourLoop.SetThree

variable {X : Params} {D : Ct}

/-- The level-`0` counterterms of the electron. -/
theorem level_zero_electron (h : Physical X) (hd : lower X D) :
    X.e ^ 2 * D.d₁ electron 0 = onShellδ₂ X ∧ X.e ^ 2 * D.d₂ electron 0 = onShellδ₂ X ∧
      X.e ^ 2 * D.dm electron 0 = onShellδm X :=
  level_zero (P₀ := X) h.he h.h₁ h.h₂ h.hγ h.hΛ h.ht hd

/-- **The level-`1` counterterms without the share of the vacuum polarization** are the total of
the split of the theory without closed loops. -/
theorem remainder_total (h : Physical X) (hd : lower X D) :
    let E := noLoopRemainder D (dressedLineShare X D).1
    ctSplitTotal X X.mγ X.Λ = (E.d₁ electron 1, E.d₂ electron 1, E.dm electron 1) := by
  intro E
  have hs := ((isDressedLineShareOnShell_iff h hd _).2 rfl).1
  obtain ⟨-, -, x, ⟨hx, ht⟩, -⟩ := QED.ChainProof.SetESplit.splitExists_reg (P₀ := X) h.he h.hm
    h.h₁ h.h₂ h.ha h.hb h.hγ h.hΛ hd hs
  exact (ctSplitTotal_eq h.he h.hγ h.hΛ h.ht
    ⟨_, _, _, _, h.h₁, h.h₂, h.ha, h.hb, D, hd, hx⟩).trans ht

/-- The values of level `0` in the notation of the weights, for counterterms that agree with `D` at
level `0`. -/
theorem zero_levels (h : Physical X) (hd : lower X D) {E : Ct}
    (h1 : E.d₁ electron 0 = D.d₁ electron 0) (h2 : E.d₂ electron 0 = D.d₂ electron 0)
    (h3 : E.dm electron 0 = D.dm electron 0) : E.d₁ electron 0 = E.d₂ electron 0 ∧
      (kineticPart X E 0 : ℂ) = -((loopUnit X : ℂ) * oneW (plainWeight X) (ctF₁ 4)) ∧
      (massPart X E 0 : ℂ) = -((loopUnit X : ℂ) * oneW (plainWeight X) (ctS₁ 4)) := by
  obtain ⟨a1, a2, a3⟩ := level_zero_electron h hd
  obtain ⟨b1, b2⟩ := onShell_forms h h.he
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h2]
    exact mul_left_cancel₀ (pow_ne_zero 2 h.he) (a1.trans a2.symm)
  · rw [← b1, kineticPart, h2, ← a2]
  · rw [← b2, massPart, h2, h3, ← a2, ← a3]
    push_cast
    ring

/-- **The counterterms of the rows with a marked photon.** -/
theorem remainder_levels (h : Physical X) (hd : lower X D) :
    let E := noLoopRemainder D (dressedLineShare X D).1
    (E.d₁ electron 0 = E.d₂ electron 0 ∧ E.d₁ electron 1 = E.d₂ electron 1) ∧
      (kineticPart X E 0 : ℂ) = -((loopUnit X : ℂ) * oneW (plainWeight X) (ctF₁ 4)) ∧
      (massPart X E 0 : ℂ) = -((loopUnit X : ℂ) * oneW (plainWeight X) (ctS₁ 4)) ∧
      2 * (kineticPart X E 1 : ℂ) =
        (loopUnit X : ℂ) ^ 2 * chargeTwo (plainWeight X) (plainWeight X) ∧
      2 * (massPart X E 1 : ℂ) =
        (loopUnit X : ℂ) ^ 2 * massTwo (plainWeight X) (plainWeight X) := by
  intro E
  have ht : ctSplitTotal X X.mγ X.Λ = (E.d₁ electron 1, E.d₂ electron 1, E.dm electron 1) :=
    remainder_total h hd
  obtain ⟨a, b, c⟩ := zero_levels (E := E) h hd
    (by simp [E, noLoopRemainder, Graded.Counterterms.withLevel])
    (by simp [E, noLoopRemainder, Graded.Counterterms.withLevel])
    (by simp [E, noLoopRemainder, Graded.Counterterms.withLevel])
  have hc := ctSplitTotal_charge_forms h h.he
  have hm := ctSplitTotal_mass_forms h h.he
  have hw := ctSplitTotal_ward (P₀ := X) h.he h.hm h.hγ h.hΛ h.ht
  rw [ht] at hc hm hw
  exact ⟨⟨a, hw⟩, b, c, hc, hm⟩

/-- **The counterterms of the rows with a raised counterterm**, if the two formulas for the shares
hold: the longitudinal parts cancel. -/
theorem share_levels (h : Physical X) (hd : lower X D) (h1 : LevelOneFormula X D)
    (h2 : LevelTwoFormula X D) :
    let E := withLineShares D (metricShares X D).1 (metricShares X D).2
    (E.d₁ electron 0 = E.d₂ electron 0 ∧ E.d₁ electron 1 = E.d₂ electron 1 ∧
        E.d₁ electron 2 = E.d₂ electron 2) ∧
      ((kineticPart X E 0 : ℂ) = -((loopUnit X : ℂ) * oneW (plainWeight X) (ctF₁ 4)) ∧
        (massPart X E 0 : ℂ) = -((loopUnit X : ℂ) * oneW (plainWeight X) (ctS₁ 4))) ∧
      ((kineticPart X E 1 : ℂ) = -(4 * (loopUnit X : ℂ) ^ 2 * oneW (metricWeight X) (ctF₁ 4)) ∧
        (massPart X E 1 : ℂ) = -(4 * (loopUnit X : ℂ) ^ 2 * oneW (metricWeight X) (ctS₁ 4))) ∧
      (kineticPart X E 2 : ℂ) =
          4 * (loopUnit X : ℂ) ^ 3 * chargeTwo (plainWeight X) (metricWeight X) ∧
        (massPart X E 2 : ℂ) =
          4 * (loopUnit X : ℂ) ^ 3 * massTwo (plainWeight X) (metricWeight X) := by
  intro E
  obtain ⟨a1, a2, a3⟩ := level_zero_electron h hd
  obtain ⟨s1, s2, s3⟩ := h1
  obtain ⟨t1, t2, t3⟩ := h2
  have he : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 h.he
  have h12 : D.d₁ electron 0 = D.d₂ electron 0 :=
    mul_left_cancel₀ (pow_ne_zero 2 h.he) (a1.trans a2.symm)
  obtain ⟨a, b, c⟩ := zero_levels (E := E) h hd
    (by simp [E, withLineShares, Graded.Counterterms.withLevel])
    (by simp [E, withLineShares, Graded.Counterterms.withLevel])
    (by simp [E, withLineShares, Graded.Counterterms.withLevel])
  have b2 : (X.e : ℂ) ^ 2 * D.d₂ electron 0 = onShellδ₂ X := by exact_mod_cast a2
  have b3 : (X.e : ℂ) ^ 2 * D.dm electron 0 = onShellδm X := by exact_mod_cast a3
  push_cast at s2 s3 t2 t3
  refine ⟨⟨a, ?_, ?_⟩, ⟨b, c⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [E, withLineShares, Graded.Counterterms.withLevel, metricShares, s1]
  · simp [E, withLineShares, Graded.Counterterms.withLevel, metricShares, t1, h12]
  · simp only [kineticPart, E, withLineShares, Graded.Counterterms.withLevel, metricShares]
    simp
    field_simp
    linear_combination s2
  · simp only [massPart, E, withLineShares, Graded.Counterterms.withLevel, metricShares]
    simp
    linear_combination s3
  · simp only [kineticPart, E, withLineShares, Graded.Counterterms.withLevel, metricShares]
    simp
    field_simp
    linear_combination t2 - (longShare X : ℂ) * b2
  · simp only [massPart, E, withLineShares, Graded.Counterterms.withLevel, metricShares]
    simp
    field_simp
    linear_combination t3 - (longShare X : ℂ) * (b3 - b2)

end QED.FourLoop.SetThree

end
