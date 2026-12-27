/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceGauss
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Gaussian moments of at most three letters

The moments are the successive derivatives of `det⁻² exp (-adj/det)` in the coefficients of the
letters. The derivatives of the determinant and of the adjugate form are read off from their exact
expansions along one coordinate.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Gauss
noncomputable section
variable {v : Fin 5 → ℝ}

theorem deriv_of_expand {f : ℝ → ℝ} {y a d e : ℝ}
    (h : ∀ x, f x = a + (x - y) * d + (x - y) ^ 2 * e) : HasDerivAt f d y := by
  have h₁ : HasDerivAt (fun x : ℝ => x - y) 1 y := (hasDerivAt_id y).sub_const y
  have h₂ := ((h₁.mul_const d).const_add a).add ((h₁.pow 2).mul_const e)
  rw [funext h]
  refine h₂.congr_deriv ?_
  simp

theorem det_deriv (v : Fin 5 → ℝ) (j : Fin 5) :
    HasDerivAt (fun x => det₂ (Function.update v j x)) (detD v j) (v j) := by
  refine deriv_of_expand (a := det₂ v) (e := detE j j / 2) fun x => ?_
  fin_cases j <;> simp [det₂, detD, detE, Function.update] <;> ring

theorem adj_deriv (v : Fin 5 → ℝ) (j : Fin 5) :
    HasDerivAt (fun x => adj₂ (Function.update v j x)) (adjD v j) (v j) := by
  refine deriv_of_expand (a := adj₂ v) (e := adjE v j j / 2) fun x => ?_
  fin_cases j <;> simp [adj₂, adjD, adjE, Function.update] <;> ring

theorem detD_deriv (v : Fin 5 → ℝ) (j i : Fin 5) :
    HasDerivAt (fun x => detD (Function.update v j x) i) (detE j i) (v j) := by
  refine deriv_of_expand (a := detD v i) (e := 0) fun x => ?_
  fin_cases j <;> fin_cases i <;> simp [detD, detE, Function.update]
  ring

theorem adjD_deriv (v : Fin 5 → ℝ) (j i : Fin 5) :
    HasDerivAt (fun x => adjD (Function.update v j x) i) (adjE v j i) (v j) := by
  refine deriv_of_expand (a := adjD v i) (e := adjF j j i / 2) fun x => ?_
  fin_cases j <;> fin_cases i <;> simp [adjD, adjE, adjF, Function.update] <;> ring

theorem adjE_deriv (v : Fin 5 → ℝ) (j i m : Fin 5) :
    HasDerivAt (fun x => adjE (Function.update v j x) i m) (adjF j i m) (v j) := by
  refine deriv_of_expand (a := adjE v i m) (e := 0) fun x => ?_
  fin_cases j <;> fin_cases i <;> fin_cases m <;>
    simp [adjE, adjF, Function.update] <;> ring

/-- The normalized Gaussian integral without letters. -/
def part (v : Fin 5 → ℝ) : ℝ := (det₂ v ^ 2)⁻¹ * exp (-(adj₂ v / det₂ v))

theorem part_deriv (h : Adm v) (j : Fin 5) :
    HasDerivAt (fun x => part (Function.update v j x)) (-(cum₁ v j * part v)) (v j) := by
  have hD := h.2.2.ne'
  have d := det_deriv v j
  have a := adj_deriv v j
  have e : Function.update v j (v j) = v := Function.update_eq_self j v
  have := ((d.fun_pow 2).fun_inv (by simpa [e] using hD)).fun_mul
    ((a.fun_div d (by simpa [e] using hD)).fun_neg.exp)
  refine this.congr_deriv ?_
  simp only [e, part, cum₁]
  field_simp
  ring

theorem cum₁_deriv (h : Adm v) (j i : Fin 5) :
    HasDerivAt (fun x => cum₁ (Function.update v j x) i) (-cum₂ v j i) (v j) := by
  have hD := h.2.2.ne'
  have d := det_deriv v j
  have a := adj_deriv v j
  have di := detD_deriv v j i
  have ai := adjD_deriv v j i
  have e : Function.update v j (v j) = v := Function.update_eq_self j v
  have hn : det₂ (Function.update v j (v j)) ≠ 0 := by simpa [e] using hD
  have := (((di.const_mul 2).fun_div d hn).fun_add (ai.fun_div d hn)).fun_sub
    ((a.fun_mul di).fun_div (d.fun_pow 2) (pow_ne_zero 2 hn))
  refine this.congr_deriv ?_
  simp only [e, cum₂]
  field_simp
  ring

theorem cum₂_deriv (h : Adm v) (j i m : Fin 5) :
    HasDerivAt (fun x => cum₂ (Function.update v j x) i m) (-cum₃ v j i m) (v j) := by
  have hD := h.2.2.ne'
  have d := det_deriv v j
  have a := adj_deriv v j
  have di := detD_deriv v j i
  have dm := detD_deriv v j m
  have ai := adjD_deriv v j i
  have am := adjD_deriv v j m
  have eim := adjE_deriv v j i m
  have e : Function.update v j (v j) = v := Function.update_eq_self j v
  have hn : det₂ (Function.update v j (v j)) ≠ 0 := by simpa [e] using hD
  have h₁ := (hasDerivAt_const (v j) (2 * detE i m)).fun_div d hn
  have h₂ := ((di.const_mul 2).fun_mul dm).fun_div (d.fun_pow 2) (pow_ne_zero 2 hn)
  have h₃ := eim.fun_div d hn
  have h₄ := (((ai.fun_mul dm).fun_add (am.fun_mul di)).fun_add (a.mul_const (detE i m))).fun_div
    (d.fun_pow 2) (pow_ne_zero 2 hn)
  have h₅ := (((a.const_mul 2).fun_mul di).fun_mul dm).fun_div (d.fun_pow 3) (pow_ne_zero 3 hn)
  refine ((((h₁.fun_sub h₂).fun_add h₃).fun_sub h₄).fun_add h₅).fun_neg.congr_deriv ?_
  simp only [e, cum₃]
  field_simp
  ring

/-- One more letter in a moment, from the derivative of the shorter one. -/
theorem step {l : List (Fin 5)} {j : Fin 5}
    (ih : ∀ {v}, Adm v → ∫ k, dens 0 0 l v k = ((π ^ 4 * (moment l v * part v) : ℝ) : ℂ))
    (h : Adm v) {d : ℝ}
    (hd : HasDerivAt (fun x => moment l (Function.update v j x)) d (v j)) :
    ∫ k, dens 0 0 (j :: l) v k =
      ((π ^ 4 * ((moment l v * cum₁ v j - d) * part v) : ℝ) : ℂ) := by
  have e : Function.update v j (v j) = v := Function.update_eq_self j v
  have h₁ := dens_deriv 0 0 h j l
  have h₂ := ((hd.fun_mul (part_deriv h j)).const_mul (π ^ 4)).ofReal_comp
  have he : (fun x => ∫ k, dens 0 0 l (Function.update v j x) k) =ᶠ[𝓝 (v j)] fun x =>
      ((π ^ 4 * (moment l (Function.update v j x) * part (Function.update v j x)) : ℝ) : ℂ) :=
    (adm_near h j).mono fun x hx => ih hx
  have := h₁.unique (h₂.congr_of_eventuallyEq he)
  rw [neg_eq_iff_eq_neg.mp this, ← Complex.ofReal_neg]
  congr 1
  simp only [e]
  ring

theorem moment_zero (h : Adm v) :
    ∫ k, dens 0 0 [] v k = ((π ^ 4 * (moment [] v * part v) : ℝ) : ℂ) := by
  rw [base_tilt 0 0 h]
  congr 1
  simp only [moment, part]
  ring

theorem moment_one (i : Fin 5) (h : Adm v) :
    ∫ k, dens 0 0 [i] v k = ((π ^ 4 * (moment [i] v * part v) : ℝ) : ℂ) := by
  rw [step moment_zero h (d := 0) (by simpa only [moment] using hasDerivAt_const (v i) (1 : ℝ))]
  congr 1
  simp only [moment]
  ring

theorem moment_two (j i : Fin 5) (h : Adm v) :
    ∫ k, dens 0 0 [j, i] v k = ((π ^ 4 * (moment [j, i] v * part v) : ℝ) : ℂ) := by
  rw [step (moment_one i) h (by simpa only [moment] using cum₁_deriv h j i)]
  congr 1
  simp only [moment]
  ring

theorem moment_three (j i m : Fin 5) (h : Adm v) :
    ∫ k, dens 0 0 [j, i, m] v k = ((π ^ 4 * (moment [j, i, m] v * part v) : ℝ) : ℂ) := by
  have hd := ((cum₁_deriv h j i).fun_mul (cum₁_deriv h j m)).fun_add (cum₂_deriv h j i m)
  rw [step (moment_two i m) h (by simpa only [moment] using hd)]
  congr 1
  simp only [moment, Function.update_eq_self]
  ring

theorem moments (l : List (Fin 5)) (hl : l.length ≤ 3) (h : Adm v) :
    ∫ k, dens 0 0 l v k = ((π ^ 4 * (moment l v * part v) : ℝ) : ℂ) := by
  match l, hl with
  | [], _ => exact moment_zero h
  | [i], _ => exact moment_one i h
  | [j, i], _ => exact moment_two j i h
  | [j, i, m], _ => exact moment_three j i m h
  | _ :: _ :: _ :: _ :: _, hl => simp only [List.length_cons] at hl; omega
end
end QED.ChainPilot.Twin.Space.Gauss

namespace QED.ChainPilot.Twin.Space

/-- The Gaussian integral of at most three letters is the corresponding moment. -/
theorem gaussMoment : GaussMoment := fun p h₀ h₁ h₂ h₃ h₄ l hl => by
  rw [Gauss.gaussian_eq, Gauss.moments l hl (Gauss.adm_coefficient h₀ h₁ h₂ h₃ h₄),
    ← Complex.ofReal_mul]
  congr 1
  simp only [Gauss.part, energy]
  field_simp
end QED.ChainPilot.Twin.Space
end
