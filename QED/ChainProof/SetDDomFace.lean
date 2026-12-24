/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomMargin
public import QED.ChainProof.SetDDomTwoDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Logarithmic coordinates on the face

On the face where the ninth parameter vanishes, the reduced quadratic form has the entries
`a + c, b + c, c`. This file records the comparison of these entries with the parameters, in the
logarithmic form used by the margin estimate.
-/

public section

open Complex

namespace QED.ChainProof.SetDModel

/-- The parameters of the face, positive except for the ninth. -/
@[expose] def domFace : Set (Fin 9 → ℝ) := {z | (∀ i : Fin 9, i ≠ 8 → 0 < z i) ∧ z 8 = 0}

/-- The first diagonal parameter. -/
@[expose] noncomputable def domA (z : Fin 9 → ℝ) : ℝ := z 0 + z 3 + z 5 * z 6 / domSigma z

/-- The second diagonal parameter. -/
@[expose] noncomputable def domB (z : Fin 9 → ℝ) : ℝ := z 1 + z 6 * z 7 / domSigma z

/-- The shared parameter. -/
@[expose] noncomputable def domC (z : Fin 9 → ℝ) : ℝ := z 2 + z 4 + z 5 * z 7 / domSigma z

variable {z : Fin 9 → ℝ} (hz : z ∈ domFace)

include hz

theorem domFace_pos : 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 2 ∧ 0 < z 3 ∧ 0 < z 4 ∧ 0 < z 5 ∧ 0 < z 6 ∧
    0 < z 7 :=
  ⟨hz.1 0 (by decide), hz.1 1 (by decide), hz.1 2 (by decide), hz.1 3 (by decide),
    hz.1 4 (by decide), hz.1 5 (by decide), hz.1 6 (by decide), hz.1 7 (by decide)⟩

theorem domSigma_face : domSigma z = z 5 + z 6 + z 7 := by rw [domSigma, hz.2, add_zero]

theorem domSigma_pos : 0 < domSigma z := by
  obtain ⟨-, -, -, -, -, h5, h6, h7⟩ := domFace_pos hz
  rw [domSigma_face hz]
  positivity

/-- The shape of the reduced form on the good part of the face. -/
@[expose] noncomputable def domShape (hc : domC z ≤ domA z) : DomShape where
  a := domA z
  b := domB z
  c := domC z
  x := z 3
  y := z 4
  ha := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := domFace_pos hz
    have := domSigma_pos hz
    unfold domA; positivity
  hb := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := domFace_pos hz
    have := domSigma_pos hz
    unfold domB; positivity
  hc := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := domFace_pos hz
    have := domSigma_pos hz
    unfold domC; positivity
  hca := hc
  hx := (domFace_pos hz).2.2.2.1.le
  hy := (domFace_pos hz).2.2.2.2.1.le

theorem domShape_quad (hc : domC z ≤ domA z) : (domShape hz hc).quad = domQuad z := by
  have hs := domSigma_pos hz
  have h8 := hz.2
  have e := domSigma_face hz
  funext h
  fin_cases h
  · change domA z + domC z = z 0 + z 3 + z 6 + z 7 + z 2 + z 4 - (z 6 + z 7) * (z 6 + z 7) /
      domSigma z
    rw [domA, domC]
    field_simp
    rw [e]; ring
  · change domB z + domC z = z 1 + z 2 + z 4 + z 7 - z 7 * z 7 / domSigma z
    rw [domB, domC]
    field_simp
    rw [e]; ring
  · change 2 * domC z = 2 * (z 2 + z 4 + z 7) - 2 * ((z 6 + z 7) * z 7 / domSigma z)
    rw [domC]
    field_simp
    rw [e]; ring
  · change -2 * (z 3 + z 4) = -2 * (z 3 + z 4) - 2 * (z 8 * (z 6 + z 7) / domSigma z)
    rw [h8]; simp
  · change -2 * z 4 = -2 * z 4 - 2 * (z 8 * z 7 / domSigma z)
    rw [h8]; simp

theorem domShape_point (hc : domC z ≤ domA z) : (domShape hz hc).point = domPoint z := by
  funext h
  rw [DomShape.point, domPoint, domShape_quad]

theorem domFace_open : z ∈ domOpen := by
  refine ⟨domSigma_pos hz, ?_⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := domFace_pos hz
  have hs := domSigma_pos hz
  have e := domSigma_face hz
  have q0 : domQuad z 0 = domA z + domC z := by
    change z 0 + z 3 + z 6 + z 7 + z 2 + z 4 - (z 6 + z 7) * (z 6 + z 7) / domSigma z = _
    rw [domA, domC]
    field_simp
    rw [e]; ring
  have q1 : domQuad z 1 = domB z + domC z := by
    change z 1 + z 2 + z 4 + z 7 - z 7 * z 7 / domSigma z = _
    rw [domB, domC]
    field_simp
    rw [e]; ring
  have q2 : domQuad z 2 = 2 * domC z := by
    change 2 * (z 2 + z 4 + z 7) - 2 * ((z 6 + z 7) * z 7 / domSigma z) = _
    rw [domC]
    field_simp
    rw [e]; ring
  have hA : 0 < domA z := by unfold domA; positivity
  have hB : 0 < domB z := by unfold domB; positivity
  have hC : 0 < domC z := by unfold domC; positivity
  rw [q0, q1, q2]
  have : (domA z + domC z) * (domB z + domC z) - (2 * domC z) ^ 2 / 4 =
      domA z * domB z + domA z * domC z + domC z * domB z := by ring
  rw [this]
  positivity

/-- The logarithms of the first five parameters. -/
@[expose] noncomputable def domLogs (z : Fin 9 → ℝ) (i : Fin 5) : ℝ :=
  Real.log (z (Fin.castLE (by norm_num) i))

end QED.ChainProof.SetDModel
