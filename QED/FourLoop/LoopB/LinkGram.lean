/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkForms

/-!
# Group IV(b): the scalar products and the variables

* `lineAt_skip`: the fourteen variables at given scalar products;
* `gramOf_lineAt`: `gramOf` recovers the scalar products from them.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace Matrix

namespace QED.FourLoop.LoopB.Link

/-- The value of a variable of a family. -/
theorem lineAt_form (S : Sec) (t : ℝ) (G : Fin 5 → Fin 5 → ℂ) (h : Fin (S.N + S.M)) :
    (S.form 4 t).lineAt G h = ∑ a : Fin 5, ∑ b : Fin 5, ((S.var h).mat a b : ℂ) / 2 * G a b +
      ((S.var h).a + (S.var h).b * t) := by
  simp [GaussForm.lineAt, Sec.form]

/-- The values of the fourteen variables at the scalar products `G`. -/
def valuesAt (E : Fin 3) (M : ℂ) (G : Fin 5 → Fin 5 → ℂ) : Fin 14 → ℂ :=
  if E = 1 then ![G 0 0,
    G 0 0 - 2 * G 0 1 + G 1 1,
    G 1 1,
    G 2 2,
    G 0 0 + 2 * G 0 4 + G 4 4 + 1,
    G 1 1 + 2 * G 1 4 + G 4 4 + 1,
    G 3 3 + (M : ℂ) ^ 2,
    G 0 0 - 2 * G 0 3 + G 3 3 + (M : ℂ) ^ 2,
    G 0 0 + 2 * G 0 2 - 2 * G 0 3 + G 2 2 - 2 * G 2 3 + G 3 3 + (M : ℂ) ^ 2,
    G 1 1 + 2 * G 1 2 - 2 * G 1 3 + G 2 2 - 2 * G 2 3 + G 3 3 + (M : ℂ) ^ 2,
    G 1 1 - 2 * G 1 3 + G 3 3 + (M : ℂ) ^ 2,
    G 2 4,
    G 3 4,
    G 0 2] else
    ![G 0 0,
      G 0 0 - 2 * G 0 1 + G 1 1,
      G 1 1,
      G 2 2,
      G 0 0 + 2 * G 0 4 + G 4 4 + 1,
      G 1 1 + 2 * G 1 4 + G 4 4 + 1,
      G 3 3 + (M : ℂ) ^ 2,
      G 2 2 - 2 * G 2 3 + G 3 3 + (M : ℂ) ^ 2,
      G 0 0 + 2 * G 0 2 - 2 * G 0 3 + G 2 2 - 2 * G 2 3 + G 3 3 + (M : ℂ) ^ 2,
      G 0 0 - 2 * G 0 3 + G 3 3 + (M : ℂ) ^ 2,
      G 1 1 - 2 * G 1 3 + G 3 3 + (M : ℂ) ^ 2,
      G 2 4,
      G 3 4,
      G 1 2]

theorem lineAt_skip (E : Fin 3) (M : ℝ) {G : Fin 5 → Fin 5 → ℂ} (hG : ∀ a b, G a b = G b a)
    (h : Fin 14) : (formX E M).lineAt G (skip h) = valuesAt E M G h := by
  rw [show (formX E M).lineAt G (skip h) = _ from lineAt_form (secX E) (M ^ 2) G (skip h)]
  have s1 := hG 1 0
  have s2 := hG 2 0
  have s3 := hG 3 0
  have s4 := hG 4 0
  have s5 := hG 2 1
  have s6 := hG 3 1
  have s7 := hG 4 1
  have s8 := hG 3 2
  have s9 := hG 4 2
  have s0 := hG 4 3
  fin_cases E <;> fin_cases h <;>
    simp [valuesAt, skip, secX, outerVars, loopVars, loopVars₀, loopVars₁, numVars, Sec.var,
      Var.mat, Fin.sum_univ_five, Fin.succAbove, s1, s2, s3, s4, s5, s6, s7, s8, s9, s0] <;> ring

/-- **The scalar products are recovered from the values of the variables**, if `p² = -1`. -/
theorem gramOf_lineAt (E : Fin 3) (M : ℝ) {G : Fin 5 → Fin 5 → ℂ} (hG : ∀ a b, G a b = G b a)
    (h4 : G 4 4 = -1) : gramOf E M (fun h => (formX E M).lineAt G (skip h)) = G := by
  simp only [lineAt_skip E M hG]
  have s1 := hG 1 0
  have s2 := hG 2 0
  have s3 := hG 3 0
  have s4 := hG 4 0
  have s5 := hG 2 1
  have s6 := hG 3 1
  have s7 := hG 4 1
  have s8 := hG 3 2
  have s9 := hG 4 2
  have s0 := hG 4 3
  funext a b
  fin_cases E <;> fin_cases a <;> fin_cases b <;>
    simp [gramOf, valuesAt, s1, s2, s3, s4, s5, s6, s7, s8, s9, s0, h4] <;> ring

end QED.FourLoop.LoopB.Link

end
