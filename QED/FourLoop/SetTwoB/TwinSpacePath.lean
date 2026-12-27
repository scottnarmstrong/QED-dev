/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpacePathCheck
import QED.FourLoop.SetTwoB.TwinSpaceSystemProof
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The system of fifty-four functions in the variable `u`

With `s = (1-u)²/u` and `0 < u < 1` the coefficients of the system are rational functions of `u`.

* `hasDerivAt_pathFun`: the functions `pathFun` solve the linear system whose coefficients are the
  quotients of the integer polynomials `pathNum` and `pathDen`.
* `pathFun_zero`, `pathFun_one`: the first two functions are `1` and `L = -log u`.
* `dressing_readOut`: the coefficients of the integrand in the fifty-four functions, with the photon
  factor and the derivative of `s`, are `r₀ + r₁ L` with the quotients `readPart` of integer
  polynomials.
* `integrand_linear`, `integrand_bilinear`: the integrand as a linear form with these coefficients,
  and as a bilinear form with rational coefficients.
* `integral_square`: the change of variables in the integral.
-/

@[expose] public section
open Real Set MeasureTheory
namespace QED.ChainPilot.Twin.Space.Path
noncomputable section
open Rows (val₁)
open Tele (Coef root root_pos root_lt eq_root)
open Sys (entryOf)
open Quadrature.Residual (lval gmat)

/-- The square of the momentum as a function of `u`. -/
def square (u : ℝ) : ℝ := (1 - u) ^ 2 / u

/-- The derivative of `square`. It is negative for `0 < u < 1`. -/
def slope (u : ℝ) : ℝ := -(1 - u ^ 2) / u ^ 2

/-- **The fifty-four functions** in the variable `u`, in the order `order`. -/
def pathFun (u : ℝ) (i : Fin 54) : ℝ := Sys.outer (square u) (order i)

section
variable {u : ℝ}

/-! ### The variable -/

theorem square_pos (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < square u :=
  div_pos (pow_pos (sub_pos.mpr hu.2) 2) hu.1

theorem root_square (hu : u ∈ Ioo (0 : ℝ) 1) : root (square u) = u := by
  have hs := square_pos hu
  have h0 := root_pos hs
  have h1 := root_lt hs
  have e := eq_root hs
  generalize root (square u) = x at *
  rw [square, div_eq_div_iff hu.1.ne' h0.ne'] at e
  have h2 : (x - u) * (1 - u * x) = 0 := by linear_combination e
  have h3 : u * x < 1 := by nlinarith [hu.1, hu.2]
  rcases mul_eq_zero.mp h2 with h | h <;> linarith

theorem square_root {s : ℝ} (hs : 0 < s) : square (root s) = s := (eq_root hs).symm

theorem root_mem {s : ℝ} (hs : 0 < s) : root s ∈ Ioo (0 : ℝ) 1 := ⟨root_pos hs, root_lt hs⟩

theorem hasDerivAt_square (hu : u ≠ 0) : HasDerivAt square (slope u) u := by
  have h := (((hasDerivAt_id u).const_sub 1).pow 2).div (hasDerivAt_id u) hu
  refine h.congr_deriv ?_
  simp only [slope, id, Pi.pow_apply]
  field_simp
  push_cast
  ring

theorem slope_eq (u : ℝ) : slope u = slopeCoef.val u := by
  simp [slope, slopeCoef, Coef.val, val₁]
  ring

/-! ### The system -/

theorem order_bijective : Function.Bijective order :=
  Finite.injective_iff_bijective.mp (by decide +kernel)

/-- A sum over all functions in the two orders. -/
theorem sum_order (f : Fin 54 → ℝ) : ∑ j, f (order j) = ∑ l, f l :=
  order_bijective.sum_comp f

/-- The coefficients of the system in `u`. -/
theorem gmat_eq (hu : u ∈ Ioo (0 : ℝ) 1) (i j : Fin 54) :
    gmat pathDen pathNum u i j = slope u * Sys.sysMatrix (order i) (order j) (square u) := by
  rw [gmat, lval_eq, lval_eq, entry_eq hu.1 hu.2 (by decide) (by decide) path_den (path_fits _)
    (path_test i j), slope_eq, Sys.sysMatrix, root_square hu]

/-- **The system in the variable `u`**: the fifty-four functions solve a homogeneous linear system
whose coefficients are quotients of integer polynomials. -/
theorem hasDerivAt_pathFun (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt pathFun (fun i => ∑ j, gmat pathDen pathNum u i j * pathFun u j) u := by
  refine hasDerivAt_pi.mpr fun i => ?_
  refine ((Sys.systemStatement _ (square_pos hu) (order i)).comp u
    (hasDerivAt_square hu.1.ne')).congr_deriv ?_
  rw [← sum_order, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gmat_eq hu, pathFun]
  ring

/-! ### The first two functions -/

theorem sqrt_square (hu : u ∈ Ioo (0 : ℝ) 1) : √(square u) = (1 - u) / √u := by
  rw [square, sqrt_div (sq_nonneg _), sqrt_sq (sub_pos.mpr hu.2).le]

/-- The angle `L = 2 arsinh (√s / 2)` is `-log u`. -/
theorem angle_eq (hu : u ∈ Ioo (0 : ℝ) 1) : 2 * arsinh (√(square u) / 2) = -log u := by
  have hv : 0 < √u := sqrt_pos.mpr hu.1
  have e : √(square u) / 2 = sinh (-log √u) := by
    rw [sinh_eq, neg_neg, exp_neg, exp_log hv, sqrt_square hu]
    have := sq_sqrt hu.1.le
    field_simp
    linear_combination this
  rw [e, arsinh_sinh, log_sqrt hu.1.le]
  ring

theorem pathFun_zero (u : ℝ) : pathFun u 0 = 1 := by
  have e : order 0 = Fin.natAdd 40 (Fin.castAdd 7 (0 : Fin 7)) := by decide
  rw [pathFun, e, Sys.outer, Fin.append_right, Sys.rim, Fin.append_left]
  rfl

theorem pathFun_one (hu : u ∈ Ioo (0 : ℝ) 1) : pathFun u 1 = -log u := by
  have e : order 1 = Fin.natAdd 40 (Fin.natAdd 7 (0 : Fin 7)) := by decide
  rw [pathFun, e, Sys.outer, Fin.append_right, Sys.rim, Fin.append_right, angle_eq hu]
  exact mul_one _

/-! ### The integrand -/

/-- The photon factor times the derivative of `s`: the coefficients of `1` and of `L`. -/
theorem dressing_eq (hu : u ∈ Ioo (0 : ℝ) 1) :
    slope u * dressing (square u) = (dressCoef 0).val u + (dressCoef 1).val u * -log u := by
  have h0 := hu.1.ne'
  have h1 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  have hr : loopRoot (square u) = (1 + u) / (1 - u) := by
    have h2 : 0 ≤ (1 + u) / (1 - u) := div_nonneg (by linarith [hu.1]) (sub_pos.mpr hu.2).le
    rw [loopRoot, ← sqrt_sq h2]
    congr 1
    rw [square]
    field_simp
    ring
  have hl : loopLog (square u) = (1 + u) / (1 - u) * -log u := by
    rw [← angle_eq hu, ← hr, loopLog]; ring
  rw [dressing_closed (square_pos hu), hl]
  have a0 : (dressCoef 0).val u = (5 - 22 * u + 22 * u ^ 3 - 5 * u ^ 4) /
      (9 * (u * (1 - u) ^ 4)) := by
    simp [dressCoef, Coef.val, val₁]; ring
  have a1 : (dressCoef 1).val u = (-3 + 6 * u + 18 * u ^ 2 + 6 * u ^ 3 - 3 * u ^ 4) /
      (9 * (u * (1 - u) ^ 4)) := by
    simp [dressCoef, Coef.val, val₁]; ring
  rw [a0, a1, slope, square]
  generalize log u = l
  field_simp
  ring

/-- The rational coefficients of the integrand: `a = 0` without `L`, `a = 1` the factor of `L`. -/
def readPart (a : Fin 2) (i : Fin 54) (u : ℝ) : ℝ :=
  lval ((readNum.getD i []).getD a []) u / lval readDen u

theorem readPart_eq (hu : u ∈ Ioo (0 : ℝ) 1) (a : Fin 2) (i : Fin 54) :
    readPart a i u = (dressCoef a).val u * Sys.readOut (order i) (square u) := by
  have hc : 0 < (dressCoef a).den := by fin_cases a <;> decide
  rw [readPart, lval_eq, lval_eq, entry_eq hu.1 hu.2 (by decide) hc (read_den a) read_fits
    (read_test i a), Sys.readOut, root_square hu]

/-- **The coefficients of the integrand**, with the photon factor and the derivative of `s`, are
`r₀ + r₁ L` with `L = -log u` and rational functions `r₀`, `r₁`. -/
theorem dressing_readOut (hu : u ∈ Ioo (0 : ℝ) 1) (i : Fin 54) :
    dressing (square u) * Sys.readOut (order i) (square u) * slope u =
      readPart 0 i u + readPart 1 i u * -log u := by
  rw [readPart_eq hu, readPart_eq hu]
  linear_combination Sys.readOut (order i) (square u) * dressing_eq hu

/-- The integrand as a linear form in the fifty-four functions. -/
theorem integrand_linear (hu : u ∈ Ioo (0 : ℝ) 1) : Sys.integrand (square u) * slope u =
    ∑ i, (readPart 0 i u + readPart 1 i u * -log u) * pathFun u i := by
  rw [Sys.integrand, ← sum_order, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dressing_readOut hu, pathFun]
  ring

/-- **The integrand as a bilinear form** in the fifty-four functions and the first two of them, with
rational coefficients. -/
theorem integrand_bilinear (hu : u ∈ Ioo (0 : ℝ) 1) : Sys.integrand (square u) * slope u =
    ∑ i, ∑ a : Fin 2, readPart a i u * pathFun u i * pathFun u (a.castLE (by norm_num)) := by
  rw [integrand_linear hu]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e0 : (0 : Fin 2).castLE (by norm_num : 2 ≤ 54) = 0 := rfl
  have e1 : (1 : Fin 2).castLE (by norm_num : 2 ≤ 54) = 1 := rfl
  rw [Fin.sum_univ_two, e0, e1, pathFun_zero, pathFun_one hu]
  ring

/-! ### The change of variables -/

theorem image_square : square '' Ioo 0 1 = Ioi 0 := by
  ext s
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact square_pos hu
  · exact fun hs => ⟨root s, root_mem hs, square_root hs⟩

theorem injOn_square : InjOn square (Ioo 0 1) := fun u hu v hv h => by
  rw [← root_square hu, h, root_square hv]

theorem abs_slope (hu : u ∈ Ioo (0 : ℝ) 1) : |slope u| = -slope u := by
  refine abs_of_neg ?_
  have h : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have := pow_pos hu.1 2
  rw [slope, neg_div]
  exact neg_neg_of_pos (by positivity)

/-- **The change of variables.** The derivative of `s` is negative. -/
theorem integral_square (f : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), f s = -∫ u in Ioo (0 : ℝ) 1, f (square u) * slope u := by
  rw [← image_square, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u hu => (hasDerivAt_square hu.1.ne').hasDerivWithinAt) injOn_square, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  simp only [smul_eq_mul]
  rw [abs_slope hu]
  ring

theorem integrable_square (f : ℝ → ℝ) : IntegrableOn f (Ioi 0) ↔
    IntegrableOn (fun u => f (square u) * slope u) (Ioo 0 1) := by
  rw [← image_square, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun u hu => (hasDerivAt_square hu.1.ne').hasDerivWithinAt) injOn_square]
  have e : IntegrableOn (fun u => |slope u| • f (square u)) (Ioo 0 1) ↔
      IntegrableOn (-fun u => f (square u) * slope u) (Ioo 0 1) := by
    refine integrableOn_congr_fun (fun u hu => ?_) measurableSet_Ioo
    simp only [Pi.neg_apply, smul_eq_mul]
    rw [abs_slope hu]
    ring
  rw [e]
  exact integrable_neg_iff

end

end
end QED.ChainPilot.Twin.Space.Path
end
