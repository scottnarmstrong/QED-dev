/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8D8UnitPowers

/-!
# The five-line families with two bubbles

The first pair is massive in both masters. The second pair is massless in I₉
and massive in I₈. The remaining line is on shell in both cases.
-/

public section

open Complex MeasureTheory Set MvPolynomial QED.DimReg QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD

/-- Symanzik polynomials in the two pairs and the on-shell line. -/
@[expose]
noncomputable def d8BubbleFamily (bothMassive : Bool) : FeynmanFamily 5 :=
  let a : MvPolynomial (Fin 5) ℝ := X 0
  let b := X 1
  let c := X 2
  let d := X 3
  let z := X 4
  let U := (a + b) * (c + d) * z + a * b * (c + d) + c * d * (a + b)
  let M := if bothMassive then (a + b) + (c + d) else a + b
  ⟨3, U, U * M + (a + b) * (c + d) * z ^ 2⟩

theorem d8BubbleFamily_homogeneous (bothMassive : Bool) :
    (d8BubbleFamily bothMassive).IsHomogeneous := by
  let ha := isHomogeneous_X (σ := Fin 5) ℝ 0
  let hb := isHomogeneous_X (σ := Fin 5) ℝ 1
  let hc := isHomogeneous_X (σ := Fin 5) ℝ 2
  let hd := isHomogeneous_X (σ := Fin 5) ℝ 3
  let hz := isHomogeneous_X (σ := Fin 5) ℝ 4
  let huv := (ha.add hb).mul (hc.add hd)
  let hU := ((huv.mul hz).add ((ha.mul hb).mul (hc.add hd))).add
    ((hc.mul hd).mul (ha.add hb))
  cases bothMassive
  · exact ⟨hU, (hU.mul (ha.add hb)).add (huv.mul (hz.pow 2))⟩
  · exact ⟨hU, (hU.mul ((ha.add hb).add (hc.add hd))).add (huv.mul (hz.pow 2))⟩

/-- The determinant in two Schwinger pairs and the on-shell parameter. -/
@[expose]
def d8BubbleU (x : Fin 5 → ℝ) : ℝ :=
  (x 0 + x 1) * (x 2 + x 3) * x 4 +
    x 0 * x 1 * (x 2 + x 3) + x 2 * x 3 * (x 0 + x 1)

theorem d8BubbleFamily_evalU (bothMassive : Bool) (x : Fin 5 → ℝ) :
    eval x (d8BubbleFamily bothMassive).U = d8BubbleU x := by
  simp only [d8BubbleFamily, d8BubbleU, map_add, map_mul, eval_X]

theorem d8BubbleFamily_evalF (bothMassive : Bool) (x : Fin 5 → ℝ) :
    eval x (d8BubbleFamily bothMassive).F = d8BubbleU x *
      (if bothMassive then (x 0 + x 1) + (x 2 + x 3) else x 0 + x 1) +
        (x 0 + x 1) * (x 2 + x 3) * x 4 ^ 2 := by
  cases bothMassive <;> simp [d8BubbleFamily, d8BubbleU]

theorem d8BubbleFamily_U_pos (bothMassive : Bool) (x : Fin 5 → ℝ) (hx : ∀ i, 0 < x i) :
    0 < eval x (d8BubbleFamily bothMassive).U := by
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  have h₄ := hx 4
  rw [d8BubbleFamily_evalU, d8BubbleU]
  positivity

theorem d8BubbleFamily_F_pos (bothMassive : Bool) (x : Fin 5 → ℝ) (hx : ∀ i, 0 < x i) :
    0 < eval x (d8BubbleFamily bothMassive).F := by
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  have hu : 0 < d8BubbleU x := by
    rw [← d8BubbleFamily_evalU bothMassive x]
    exact d8BubbleFamily_U_pos bothMassive x hx
  rw [d8BubbleFamily_evalF]
  split <;> positivity

theorem d8BubbleFamily_projA (bothMassive : Bool) (ε : ℂ) :
    (d8BubbleFamily bothMassive).projA (fun _ => 1) (d8UnitDim ε) = 3 * ε - 1 := by
  simp [FeynmanFamily.projA, d8BubbleFamily, d8UnitDim]
  ring

theorem d8BubbleFamily_projB (bothMassive : Bool) (ε : ℂ) :
    (d8BubbleFamily bothMassive).projB (fun _ => 1) (d8UnitDim ε) = 3 - 4 * ε := by
  simp [FeynmanFamily.projB, d8BubbleFamily, d8UnitDim]
  ring

end QED.ThreeLoopD
