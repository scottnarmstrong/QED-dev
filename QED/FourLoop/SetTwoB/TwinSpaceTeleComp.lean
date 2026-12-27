/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceTeleSystem
public import QED.FourLoop.SetTwoB.TwinSpaceFlowValue
public import QED.FourLoop.SetTwoB.TwinSpaceDressing
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Sixteen functions of the two photon squares and their first order systems

The functions are `1`, the root `disc t`, the angle `2 arsinh (√t/2)`, their product, six averages
over the two photon momenta, and the six averages multiplied by `disc t` times the angle. For
`0 < s < t` their derivatives in `s` and in `t` are combinations of the same sixteen functions. The
coefficients are rational functions of `t` and of the variable `x = root s` with `s = (1-x)²/x`.
-/

@[expose] public section

open Real
namespace QED.ChainPilot.Twin.Space.Tele
noncomputable section
open Rows Flow

variable {s t : ℝ}

/-- The variable `x` in `(0, 1)` with `s = (1-x)²/x`. -/
def root (s : ℝ) : ℝ := phi s / (1 + phi s)

theorem root_pos (hs : 0 < s) : 0 < root s := by
  have := AverageMean.phi_pos hs
  unfold root; positivity

theorem root_lt (hs : 0 < s) : root s < 1 := by
  have := AverageMean.phi_pos hs
  rw [root, div_lt_one (by positivity)]; linarith

theorem phi_root (hs : 0 < s) : phi s = root s / (1 - root s) := by
  have h := AverageMean.phi_pos hs
  have h₁ : 1 + phi s ≠ 0 := by positivity
  have h₂ : 1 - root s = 1 / (1 + phi s) := by rw [root]; field_simp; ring
  rw [h₂, root]; field_simp

theorem eq_root (hs : 0 < s) : s = (1 - root s) ^ 2 / root s := by
  have h := AverageMean.phi_pos hs
  have e := AverageMean.phi_eq hs
  have h₁ : 1 + phi s ≠ 0 := by positivity
  have h₂ : 1 - root s = 1 / (1 + phi s) := by rw [root]; field_simp; ring
  rw [h₂, root]; field_simp; linear_combination e

theorem disc_sq (hs : 0 < s) : disc s ^ 2 = s ^ 2 + 4 * s := sq_sqrt (by positivity)

theorem phi_disc (hs : 0 < s) : phi s = (disc s - s) / (2 * s) := by
  have h := AverageMean.disc_pos hs
  have h₁ : s + disc s ≠ 0 := by positivity
  rw [phi, div_eq_div_iff h₁ (by positivity)]
  linear_combination -(disc_sq hs)

theorem disc_root (hs : 0 < s) : disc s = (1 - root s ^ 2) / root s := by
  have h₀ := (root_pos hs).ne'
  have h₁ : 1 - root s ≠ 0 := (sub_pos.mpr (root_lt hs)).ne'
  have a := phi_disc hs
  have e : disc s = 2 * s * phi s + s := by rw [a]; field_simp; ring
  have k : s * root s = (1 - root s) ^ 2 := by
    nth_rw 1 [eq_root hs]; field_simp
  rw [e, phi_root hs, eq_div_iff h₀]
  generalize root s = x at *
  field_simp
  linear_combination (1 + x) * k

/-- The factors of the denominators do not vanish. -/
theorem good (hs : 0 < s) (h : s < t) : Good (root s) t := by
  have ht := hs.trans h
  have h₀ := root_pos hs
  have h₁ := sub_pos.mpr (root_lt hs)
  have e := eq_root hs
  have hq := quad_pos hs ht
  rw [quad] at hq
  have hd : 0 < t - s := sub_pos.mpr h
  generalize root s = x at *
  have e₁ : x * s = (1 - x) ^ 2 := by rw [e]; field_simp
  have h₂ : 0 < 1 - x + x ^ 2 := by positivity
  have p₁ : 0 < x * (t - s) := by positivity
  have p₂ : 0 < x * (t + s + 4) := by positivity
  have p₃ : 0 < x ^ 2 * ((s - t) ^ 2 + 8 * (s + t) + 16) := by positivity
  intro f hf
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [val₂, val₁] <;> push_cast <;> refine ne_of_gt ?_
  · linarith
  · linarith
  · linarith
  · nlinarith [sq_nonneg x]
  · linarith
  · nlinarith [sq_nonneg x]
  · linarith
  · linarith
  · have : x * (t - s) = x * t - (1 - x) ^ 2 := by rw [mul_sub, e₁]
    rw [this] at p₁; linarith
  · have : x * (t + s + 4) = x * t + (1 - x) ^ 2 + 4 * x := by rw [← e₁]; ring
    rw [this] at p₂; linarith
  · have : x ^ 2 * ((s - t) ^ 2 + 8 * (s + t) + 16) =
        ((1 - x) ^ 2 - x * t) ^ 2 + 8 * x * (1 - x) ^ 2 + 8 * x ^ 2 * t + 16 * x ^ 2 := by
      rw [← e₁]; ring
    rw [this] at p₃; linarith

/-! ### The functions -/

/-- The angle `2 arsinh (√t/2)`. -/
def angle (t : ℝ) : ℝ := 2 * arsinh (√t / 2)

/-- The product of the root and the angle. -/
def arc (t : ℝ) : ℝ := disc t * angle t

/-- The logarithmic derivative `(t+2)/(t(t+4))` of the root. -/
def slope (t : ℝ) : ℝ := (t + 2) / (t * (t + 4))

/-- The sixteen functions. -/
def comp (c : Fin 16) (s t : ℝ) : ℝ :=
  ![1, disc t, angle t, arc t, entry 0 s t, entry 1 s t, entry 3 s t, entry 4 s t, entry 5 s t,
    entry 6 s t, entry 0 s t * arc t, entry 1 s t * arc t, entry 3 s t * arc t, entry 4 s t * arc t,
    entry 5 s t * arc t, entry 6 s t * arc t] c

/-- Their derivatives in `t`. -/
def compSecond (c : Fin 16) (s t : ℝ) : ℝ :=
  ![0, slope t * disc t, 1 / disc t, 1 + slope t * arc t,
    speed 0 s t, speed 1 s t, speed 3 s t, speed 4 s t, speed 5 s t, speed 6 s t,
    speed 0 s t * arc t + entry 0 s t * (1 + slope t * arc t),
    speed 1 s t * arc t + entry 1 s t * (1 + slope t * arc t),
    speed 3 s t * arc t + entry 3 s t * (1 + slope t * arc t),
    speed 4 s t * arc t + entry 4 s t * (1 + slope t * arc t),
    speed 5 s t * arc t + entry 5 s t * (1 + slope t * arc t),
    speed 6 s t * arc t + entry 6 s t * (1 + slope t * arc t)] c

/-- Their derivatives in `s`. -/
def compFirst (c : Fin 16) (s t : ℝ) : ℝ :=
  ![0, 0, 0, 0, speed 0 t s, speed 1 t s, speed 2 t s, speed 5 t s, speed 4 t s, speed 6 t s,
    speed 0 t s * arc t, speed 1 t s * arc t, speed 2 t s * arc t, speed 5 t s * arc t,
    speed 4 t s * arc t, speed 6 t s * arc t] c

theorem disc_deriv (ht : 0 < t) : HasDerivAt disc (slope t * disc t) t := by
  have hp : 0 < t ^ 2 + 4 * t := by positivity
  have h := ((hasDerivAt_pow 2 t).add ((hasDerivAt_id t).const_mul 4)).sqrt hp.ne'
  refine h.congr_deriv ?_
  have hd := AverageMean.disc_pos ht
  have e := disc_sq ht
  change _ / (2 * disc t) = _
  rw [slope, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  linear_combination (-(2 * (t + 2))) * e

theorem angle_deriv (ht : 0 < t) : HasDerivAt angle (1 / disc t) t := by
  have hq := sqrt_pos.mpr ht
  have h := (((hasDerivAt_sqrt ht.ne').div_const 2).arsinh).const_mul 2
  refine h.congr_deriv ?_
  have e : √(1 + (√t / 2) ^ 2) = √(t + 4) / 2 := by
    rw [show 1 + (√t / 2) ^ 2 = (t + 4) / 2 ^ 2 by rw [div_pow, sq_sqrt ht.le]; ring,
      sqrt_div (by positivity), sqrt_sq (by norm_num)]
  have d : disc t = √t * √(t + 4) := by
    rw [disc, ← sqrt_mul ht.le]; congr 1; ring
  have hr : 0 < √(t + 4) := sqrt_pos.mpr (by positivity)
  simp only [e, d, smul_eq_mul]
  field_simp

theorem arc_deriv (ht : 0 < t) : HasDerivAt arc (1 + slope t * arc t) t := by
  refine ((disc_deriv ht).fun_mul (angle_deriv ht)).congr_deriv ?_
  have hd := (AverageMean.disc_pos ht).ne'
  rw [arc]; field_simp; ring

/-- **The derivatives in `t`.** -/
theorem comp_second (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (c : Fin 16) :
    HasDerivAt (fun t => comp c s t) (compSecond c s t) t := by
  have e (n : Fin 7) := flow_second hs ht h n
  have a := arc_deriv ht
  fin_cases c
  · exact hasDerivAt_const t 1
  · exact disc_deriv ht
  · exact angle_deriv ht
  · exact a
  · exact e 0
  · exact e 1
  · exact e 3
  · exact e 4
  · exact e 5
  · exact e 6
  · exact (e 0).fun_mul a
  · exact (e 1).fun_mul a
  · exact (e 3).fun_mul a
  · exact (e 4).fun_mul a
  · exact (e 5).fun_mul a
  · exact (e 6).fun_mul a

/-- **The derivatives in `s`.** -/
theorem comp_first (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (c : Fin 16) :
    HasDerivAt (fun s => comp c s t) (compFirst c s t) s := by
  have e (n : Fin 7) := flow_first hs ht h n
  fin_cases c
  · exact hasDerivAt_const s 1
  · exact hasDerivAt_const s _
  · exact hasDerivAt_const s _
  · exact hasDerivAt_const s _
  · exact e 0
  · exact e 1
  · exact e 3
  · exact e 4
  · exact e 5
  · exact e 6
  · exact (e 0).mul_const _
  · exact (e 1).mul_const _
  · exact (e 3).mul_const _
  · exact (e 4).mul_const _
  · exact (e 5).mul_const _
  · exact (e 6).mul_const _

end
end QED.ChainPilot.Twin.Space.Tele
end
