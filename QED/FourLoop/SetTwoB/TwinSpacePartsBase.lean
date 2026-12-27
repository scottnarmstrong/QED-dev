/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceGoals
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The derivative of Gaussian moments in the parameter of the first line

The parameter of the first electron line multiplies the sum of the letters `0` and `3`. Its
derivative therefore inserts minus this sum into a Gaussian moment.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Parts
noncomputable section
variable {u : ℝ → Fin 5 → ℝ} {t : ℝ}

/-- A curve of coefficients which moves with unit speed in the letters `0` and `3`. -/
def Moves (u : ℝ → Fin 5 → ℝ) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun s => u s i) ((![1, 0, 0, 1, 0] : Fin 5 → ℝ) i) t

theorem det_deriv (h : Moves u t) :
    HasDerivAt (fun s => det₂ (u s)) (detD (u t) 0 + detD (u t) 3) t := by
  refine (((h 0).mul (h 1)).sub ((h 2).pow 2)).congr_deriv ?_
  simp [detD]

theorem adj_deriv (h : Moves u t) :
    HasDerivAt (fun s => adj₂ (u s)) (adjD (u t) 0 + adjD (u t) 3) t := by
  refine ((((h 1).mul ((h 3).pow 2)).sub ((((h 2).const_mul 2).mul (h 3)).mul (h 4))).add
    ((h 0).mul ((h 4).pow 2))).congr_deriv ?_
  simp [adjD]
  ring

theorem detD_deriv (h : Moves u t) (i : Fin 5) :
    HasDerivAt (fun s => detD (u s) i) (detE 0 i + detE 3 i) t := by
  fin_cases i
  · exact (h 1).congr_deriv (by simp [detE])
  · exact (h 0).congr_deriv (by simp [detE])
  · exact ((h 2).const_mul 2).neg.congr_deriv (by simp [detE])
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [detE])
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [detE])

theorem adjD_deriv (h : Moves u t) (i : Fin 5) :
    HasDerivAt (fun s => adjD (u s) i) (adjE (u t) 0 i + adjE (u t) 3 i) t := by
  fin_cases i
  · exact ((h 4).pow 2).congr_deriv (by simp [adjE])
  · exact ((h 3).pow 2).congr_deriv (by simp [adjE])
  · exact (((h 3).const_mul 2).mul (h 4)).neg.congr_deriv (by simp [adjE])
  · exact ((((h 1).mul (h 3)).sub ((h 2).mul (h 4))).const_mul 2).congr_deriv (by simp [adjE])
  · exact ((((h 0).mul (h 4)).sub ((h 2).mul (h 3))).const_mul 2).congr_deriv
      (by simp [adjE]; ring)

theorem adjE_deriv (h : Moves u t) (i j : Fin 5) :
    HasDerivAt (fun s => adjE (u s) i j) (adjF 0 i j + adjF 3 i j) t := by
  have h₀ := hasDerivAt_const t (0 : ℝ)
  have hp (k : Fin 5) := (h k).const_mul 2
  have hn (k : Fin 5) := ((h k).const_mul 2).neg
  fin_cases i <;> fin_cases j <;>
  first
  | exact h₀.congr_deriv (by simp [adjF])
  | exact (hp 0).congr_deriv (by simp [adjF])
  | exact (hp 1).congr_deriv (by simp [adjF])
  | exact (hp 3).congr_deriv (by simp [adjF])
  | exact (hp 4).congr_deriv (by simp [adjF])
  | exact (hn 2).congr_deriv (by simp [adjF])
  | exact (hn 3).congr_deriv (by simp [adjF])
  | exact (hn 4).congr_deriv (by simp [adjF])

theorem cum₁_deriv (h : Moves u t) (hd : det₂ (u t) ≠ 0) (i : Fin 5) :
    HasDerivAt (fun s => cum₁ (u s) i) (-(cum₂ (u t) 0 i + cum₂ (u t) 3 i)) t := by
  have d := det_deriv h
  have a := adj_deriv h
  have di := detD_deriv h i
  have ai := adjD_deriv h i
  refine ((((di.const_mul 2).div d hd).add (ai.div d hd)).sub
    ((a.mul di).div (d.pow 2) (pow_ne_zero 2 hd))).congr_deriv ?_
  simp only [cum₂, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

theorem cum₂_deriv (h : Moves u t) (hd : det₂ (u t) ≠ 0) (i j : Fin 5) :
    HasDerivAt (fun s => cum₂ (u s) i j) (-(cum₃ (u t) 0 i j + cum₃ (u t) 3 i j)) t := by
  have d := det_deriv h
  have a := adj_deriv h
  have di := detD_deriv h i
  have dj := detD_deriv h j
  have ai := adjD_deriv h i
  have aj := adjD_deriv h j
  have e := adjE_deriv h i j
  have h₁ := (hasDerivAt_const t (2 * detE i j)).div d hd
  have h₂ := ((di.const_mul 2).mul dj).div (d.pow 2) (pow_ne_zero 2 hd)
  have h₃ := e.div d hd
  have h₄ := (((ai.mul dj).add (aj.mul di)).add (a.mul_const (detE i j))).div (d.pow 2)
    (pow_ne_zero 2 hd)
  have h₅ := (((a.const_mul 2).mul di).mul dj).div (d.pow 3) (pow_ne_zero 3 hd)
  refine ((((h₁.sub h₂).add h₃).sub h₄).add h₅).neg.congr_deriv ?_
  simp only [cum₃, Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
  field_simp
  ring

/-- The Gaussian moment with its determinant and exponential. -/
def value (l : List (Fin 5)) (u : Fin 5 → ℝ) : ℝ :=
  moment l u / det₂ u ^ 2 * exp (-(adj₂ u / det₂ u))

theorem scale_deriv (h : Moves u t) (hd : det₂ (u t) ≠ 0) {m : ℝ → ℝ} {m' : ℝ}
    (hm : HasDerivAt m m' t) :
    HasDerivAt (fun s => m s / det₂ (u s) ^ 2 * exp (-(adj₂ (u s) / det₂ (u s))))
      ((m' - m t * (cum₁ (u t) 0 + cum₁ (u t) 3)) / det₂ (u t) ^ 2 *
        exp (-(adj₂ (u t) / det₂ (u t)))) t := by
  have d := det_deriv h
  have a := adj_deriv h
  refine ((hm.div (d.pow 2) (pow_ne_zero 2 hd)).mul (a.div d hd).neg.exp).congr_deriv ?_
  simp only [cum₁, Pi.pow_apply, Pi.neg_apply, Pi.div_apply]
  field_simp
  ring

/-- The derivative inserts the first line, for one letter. -/
theorem one_deriv (h : Moves u t) (hd : det₂ (u t) ≠ 0) (i : Fin 5) :
    HasDerivAt (fun s => value [i] (u s)) (-(value [0, i] (u t) + value [3, i] (u t))) t := by
  refine (scale_deriv h hd (cum₁_deriv h hd i)).congr_deriv ?_
  simp only [value, moment]
  ring

/-- The derivative inserts the first line, for two letters. -/
theorem two_deriv (h : Moves u t) (hd : det₂ (u t) ≠ 0) (i j : Fin 5) :
    HasDerivAt (fun s => value [i, j] (u s))
      (-(value [0, i, j] (u t) + value [3, i, j] (u t))) t := by
  refine (scale_deriv h hd (((cum₁_deriv h hd i).mul (cum₁_deriv h hd j)).add
    (cum₂_deriv h hd i j))).congr_deriv ?_
  simp only [value, moment, Pi.add_apply, Pi.mul_apply]
  ring
end
end QED.ChainPilot.Twin.Space.Parts
end
