/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceFlow
import Mathlib.Tactic.Ring

/-!
# The derivatives of the seven averages written out
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space.Flow

variable {s t : ℝ}

/-- The derivative of the average of `1/C`. -/
theorem speedOne (hs : 0 < s) (ht : 0 < t) : speed 0 s t = (
      1 / (s - t) +
      (-1) / (s - t) * average 0 0 1 s t +
      (-s - 3*t - 4) / (s - t) * average 0 0 2 s t +
      (-s + 3*t + 2) / (s - t)^2 * average (-1) 0 1 s t +
      (-2*s - 2) / (s - t)^2 * average 0 (-1) 1 s t) / t := by
  simp only [speed, scale, coefs, coefsOne, reduced, Ratio.eval, List.map,
    List.sum_cons, List.sum_nil, Fin.isValue, Matrix.cons_val, averages.one s t hs ht]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The derivative of the average of `1/C²`. -/
theorem speedTwo (hs : 0 < s) (ht : 0 < t) : speed 1 s t = (
      (s + 3*t + 4) / ((s - t) * quad s t) +
      (-s^2 + 2*s*t - 3*s - t^2 + 7*t + 4) / ((s - t) * quad s t) * average 0 0 1 s t +
      (-s^3 + 2*s^2*t - 7*s^2 - s*t^2 + 14*s*t - 8*s + 9*t^2 + 40*t + 16) / ((s - t) *
        quad s t) * average 0 0 2 s t +
      (s^2 - 8*s*t + 2*s - 9*t^2 - 26*t - 8) / ((s - t)^2 * quad s t) * average (-1) 0
        1 s t +
      (2*s^2 + 14*s*t + 10*s + 14*t + 8) / ((s - t)^2 * quad s t) * average 0 (-1) 1 s t) / t := by
  simp only [speed, scale, coefs, coefsTwo, reduced, Ratio.eval, List.map,
    List.sum_cons, List.sum_nil, Fin.isValue, Matrix.cons_val, averages.one s t hs ht]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The derivative of the average of `A/C`. -/
theorem speedLeft (hs : 0 < s) (ht : 0 < t) : speed 2 s t = (
      s / (s - t) +
      (-t) / (s - t) * average 0 0 1 s t +
      (-3*s*t - t^2 - 4*t) / (s - t) * average 0 0 2 s t +
      (-s^2 + s*t + 2*t^2 + 2*t) / (s - t)^2 * average (-1) 0 1 s t +
      (-2*s*t - 2*t) / (s - t)^2 * average 0 (-1) 1 s t) / t := by
  simp only [speed, scale, coefs, coefsLeft, reduced, Ratio.eval, List.map,
    List.sum_cons, List.sum_nil, Fin.isValue, Matrix.cons_val, averages.one s t hs ht]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The derivative of the average of `B/C`. -/
theorem speedRight (hs : 0 < s) (ht : 0 < t) : speed 3 s t = (
      t / (s - t) +
      (-t) / (s - t) * average 0 0 1 s t +
      (-3*s*t - t^2 - 4*t) / (s - t) * average 0 0 2 s t +
      (s*t + t^2 + 2*t) / (s - t)^2 * average (-1) 0 1 s t +
      (-s^2 - 2*s*t + t^2 - 2*t) / (s - t)^2 * average 0 (-1) 1 s t) / t := by
  simp only [speed, scale, coefs, coefsRight, reduced, Ratio.eval, List.map,
    List.sum_cons, List.sum_nil, Fin.isValue, Matrix.cons_val, averages.one s t hs ht]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The derivative of the average of `1/(A C)`. -/
theorem speedFirst (hs : 0 < s) (ht : 0 < t) : speed 4 s t = (
      1 / ((t + 4) * (s - t)) +
      (-1) / (t + 4) * phi s +
      (s - t - 1) / ((t + 4) * (s - t)) * average 0 0 1 s t +
      (s - 5*t - 4) / ((t + 4) * (s - t)) * average 0 0 2 s t +
      (-s + 3*t + 2) / ((t + 4) * (s - t)^2) * average (-1) 0 1 s t +
      (-2*s - 2) / ((t + 4) * (s - t)^2) * average 0 (-1) 1 s t +
      (-2) / (t + 4) * average 1 0 1 s t) / t := by
  simp only [speed, scale, coefs, coefsFirst, reduced, Ratio.eval, List.map,
    List.sum_cons, List.sum_nil, Fin.isValue, Matrix.cons_val, averages.one s t hs ht,
    averages.first s t hs ht]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The derivative of the average of `1/(B C)`. -/
theorem speedSecond (hs : 0 < s) (ht : 0 < t) : speed 5 s t = (
      1 / ((t + 4) * (s - t)) +
      (s - t - 1) / ((t + 4) * (s - t)) * average 0 0 1 s t +
      (s - 5*t - 4) / ((t + 4) * (s - t)) * average 0 0 2 s t +
      (-3*s + 5*t + 2) / ((t + 4) * (s - t)^2) * average (-1) 0 1 s t +
      (-2*t - 2) / ((t + 4) * (s - t)^2) * average 0 (-1) 1 s t +
      (-2) / (t + 4) * average 0 1 1 s t) / t := by
  simp only [speed, scale, coefs, coefsSecond, reduced, Ratio.eval, List.map,
    List.sum_cons, List.sum_nil, Fin.isValue, Matrix.cons_val, averages.one s t hs ht]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The derivative of the average of `1/(A B C)`. -/
theorem speedKite (hs : 0 < s) (ht : 0 < t) : speed 6 s t = (
      1 / ((t + 4) * s * (s - t)) +
      (-1) / ((t + 4) * (s + t + 4)) * phi s +
      1 / (s * (s + t + 4)) * phi t +
      (-1) / ((t + 4) * (s + t + 4)) * (phi s * phi t) +
      (s^2 - 2*s*t - 5*s + t^2 + 3*t - 4) / ((t + 4) * s * (s - t) * (s + t + 4)) * average
        0 0 1 s t +
      (s^2 - 8*s*t - 16*s - t^2 - 8*t - 16) / ((t + 4) * s * (s - t) * (s + t + 4)) *
        average 0 0 2 s t +
      (-2*s^2 + 4*s*t + 2*s + 2*t^2 + 10*t + 8) / ((t + 4) * s * (s + t + 4) * (s - t)^2) *
        average (-1) 0 1 s t +
      (-s^2 - 4*s*t - 14*s + t^2 + 2*t - 8) / ((t + 4) * s * (s + t + 4) * (s - t)^2) *
        average 0 (-1) 1 s t +
      (-1) / ((t + 4) * (s + t + 4)) * average 1 0 1 s t +
      (-1) / ((t + 4) * (s + t + 4)) * average 0 1 1 s t +
      (-1) * average 1 1 1 s t) / t := by
  simp only [speed, scale, coefs, coefsKite, reduced, Ratio.eval, List.map,
    List.sum_cons, List.sum_nil, Fin.isValue, Matrix.cons_val, averages.one s t hs ht,
    averages.first s t hs ht,
    averages.second s t hs ht,
    averages.both s t hs ht]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

end QED.ChainPilot.Twin.Space.Flow
end
