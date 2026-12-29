/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.Factors
public import QED.FourLoop.LineTrace.Charge
import all QED.FourLoop.GroupV.TraceLabels.Factors

/-! # The charge reading of a vertex from the value of its line

`factorTest` covers self-energies and vertices with the Pauli projection. The terms of the sets 2,
4, 5 and 6 also have vertices `.vertex false w p j k` with the charge reading: one trace with the
direction of the outer momentum at the external vertex.

* `wordLabels_charge`: **one word**, with this trace `chargeSum`;
* `factorLabels_charge`: **the factor is the sum over its words**; `chargeFits_of_test`: its
  conditions as a test. -/

@[expose] public section

open Finset QED.DimReg QED.DimReg.FormalTrace QED.DimReg.GaussCert
open QED.FourLoop.LineTrace hiding Point
open QED.FourLoop.LineTrace (Point)
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.TraceLabels
noncomputable section
variable {q M : ℕ} {mask : Fin q → Finset Photon} {D : Fin 5 → Fin 5 →
    MvPolynomial (Fin (4 + q + M)) ℝ}
  {Δ : Data (LabelSum (4 + q + M))} {num : List (ℕ × ℤ) → ℕ} {d : ℝ}

theorem chargeSum_eq (h : Matches mask D Δ num d) (v : List (Word.Point 4)) :
    chargeSum Δ (v.map toLinePoint) = numeratorLabels (readingPoly D v .charge d) := by
  have h1 : lineTrace Δ [.prop outP] (.vec outP) (.idx 1) (v.map toLinePoint) =
      numeratorLabels (loopTrace D d v [restFactor] (.vec 1) (.idx 1)) := by
    refine lineTrace_eq h v ?_ letter_out (letter_idx 1)
    simp only [List.map_cons, List.map_nil, on_out]
  rw [chargeSum, h1, readingPoly, applyReading]
  exact (map_neg _ _).symm

/-- **A word with the charge reading.** -/
theorem wordLabels_charge (h : Matches mask D Δ num d) (hi : Function.Injective mask)
    {v : List (Word.Point 4)}
    (hc : HasLinesIn mask v) : wordLabels mask D d (1, .charge, v) = ((1 / 2 : ℝ) ^ lineCount v) •
        (photonMonomial M v *
      (lineInv Δ num (v.map toLinePoint) * chargeSum Δ (v.map toLinePoint))) := by
  rw [wordLabels_eq h hi hc, chargeSum_eq h, Rat.cast_one, one_mul]

/-- The finite conditions for a vertex with the charge reading. -/
structure ChargeFits (mask : Fin q → Finset Photon) (w : List Photon) (p j k n : ℕ)
    (v₀ : List (Word.Point 4)) : Prop where
  covered : ∀ v ∈ factorWords (.vertex false w p j k), HasLinesIn mask v
  lineCount : ∀ v ∈ factorWords (.vertex false w p j k), lineCount v = n
  photons : ∀ v ∈ factorWords (.vertex false w p j k), ∀ i, Word.Point.photon i ∈ v ↔
      Word.Point.photon i ∈ v₀

/-- **A vertex with the charge reading is the sum of the values of its words**, times the label of
the photons and `(1/2) ^ n` for its `n` lines. -/
theorem factorLabels_charge (h : Matches mask D Δ num d) (hi : Function.Injective mask)
    {w : List Photon} {p j k n : ℕ}
    {v₀ : List (Word.Point 4)} (hx : ChargeFits mask w p j k n v₀) :
    factorLabels mask D d (.vertex false w p j k) = ((1 / 2 : ℝ) ^ n) • (photonMonomial M v₀ *
      ((factorWords (.vertex false w p j k)).map fun v => lineInv Δ num (v.map toLinePoint) *
          chargeSum Δ (v.map toLinePoint)).sum) := by
  rw [← List.sum_map_mul_left, List.smul_sum, List.map_map, factorLabels, ReadingFactor.words,
      List.map_map]
  refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
  have hph : photonMonomial (q := q) M v = photonMonomial M v₀ := by
    simp only [photonMonomial, hx.photons v hv]
  rw [Function.comp_apply, wordLabels_charge h hi (hx.covered v hv), hx.lineCount v hv, hph,
      Function.comp_apply]

/-- The conditions as a test. -/
def chargeTest (mask : Fin q → Finset Photon) (w : List Photon) (p j k n : ℕ)
    (v₀ : List (Word.Point 4)) : Bool :=
  (factorWords (.vertex false w p j k)).all fun v => decide (HasLinesIn mask v) && decide
      (lineCount v = n) &&
    decide (∀ i, Word.Point.photon i ∈ v ↔ Word.Point.photon i ∈ v₀)
theorem chargeFits_of_test {w : List Photon} {p j k n : ℕ} {v₀ : List (Word.Point 4)}
    (h : chargeTest mask w p j k n v₀ = true) :
    ChargeFits mask w p j k n v₀ := by
  simp only [chargeTest, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun v hv => (h v hv).1.1, fun v hv => (h v hv).1.2, fun v hv => (h v hv).2⟩
end
end QED.FourLoop.GroupV.TraceLabels
