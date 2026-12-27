/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerWard
public import QED.FourLoop.SetOneD.Num.InnerValue
public import QED.FourLoop.SetOneD.InnerBlockValue
public import QED.FourLoop.SetOneD.Num.StartShiftBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integrals of the weights with both photons in the dimension `d`

For every weight of an inner loop that contains both photons: it is integrable over the parameters
of its lines, with the given integral (`Valued`). The integrals of the vertices in the lines of the
crossed and of the nested self-energy are named and not computed (`endValue`, `midValue`,
`outerValue`, `innerValue`); by the Ward identities they cancel in the sum of the subtraction terms.
The integrals in front of the loop with the mass insertion are the summands of `markTotal`
(`markTotal_split`).
-/

@[expose] public section

open MeasureTheory Set
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron (Valued merged_first merged_middle divided merged)

noncomputable section

/-- The integral of a vertex in the first line of the crossed self-energy. -/
def endValue (d a b : ℝ) : ℝ := ∫ x in posT 3, x 0 * endVertex d a b x

/-- The integral of a vertex in the middle line of the crossed self-energy. -/
def midValue (d a b : ℝ) : ℝ := ∫ x in posT 3, x 1 * midVertex d a b x

/-- The integral of a vertex in the first outer line of the nested self-energy. -/
def outerValue (d a b : ℝ) : ℝ := ∫ x in posT 3, x 0 * outerVertex d a b (x 0 + x 2) (x 1)

/-- The integral of a vertex in the inner line of the nested self-energy. -/
def innerValue (d a b : ℝ) : ℝ := ∫ x in posT 3, x 1 * innerVertex d a b (x 0 + x 2) (x 1)

/-- The integral of `crossedWave`. -/
def crossedWaveValue (d a b : ℝ) : ℝ := ∫ x in posT 3, crossedWave d a b x

/-- The integral of `nestedWave`. -/
def nestedWaveValue (d a b : ℝ) : ℝ := ∫ x in posT 3, nestedWave d a b x

variable {a b d : ℝ}

/-! ### Vertices -/

theorem end_valued (hd : 3 < d) (ha : 0 < a) (hb : 0 < b) :
    Valued (fun β : Fin 4 → ℝ => endVertex d a b ![β 0 + β 3, β 1, β 2]) (endValue d a b) :=
  (divided (crossed_first hd ha hb)).congr fun β => by rw [merged_first]

theorem mid_valued (hd : 3 < d) (ha : 0 < a) (hb : 0 < b) :
    Valued (fun β : Fin 4 → ℝ => midVertex d a b ![β 0, β 1 + β 3, β 2]) (midValue d a b) :=
  (divided (crossed_second hd ha hb)).congr fun β => by rw [merged_middle]

theorem outer_valued (hd : 3 < d) (hd4 : d ≤ 4) (ha : 0 < a) (hb : 0 < b) :
    Valued (fun β : Fin 4 → ℝ => outerVertex d a b (β 0 + β 2 + β 3) (β 1)) (outerValue d a b) :=
  (divided (f := fun x => outerVertex d a b (x 0 + x 2) (x 1)) (nested_first hd hd4 ha hb)).congr
    fun β => by
      rw [merged_first]
      exact congrArg (fun w => outerVertex d a b w (β 1)) (add_right_comm _ _ _)

theorem inner_valued (hd : 3 < d) (hd4 : d ≤ 4) (ha : 0 < a) (hb : 0 < b) :
    Valued (fun β : Fin 4 → ℝ => innerVertex d a b (β 0 + β 2) (β 1 + β 3)) (innerValue d a b) :=
  (divided (f := fun x => innerVertex d a b (x 0 + x 2) (x 1)) (nested_second hd hd4 ha hb)).congr
    fun β => by
      rw [merged_middle]
      rfl

/-! ### One loop next to the other -/

theorem vertices_valued (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) : Valued (fun β : Fin 4 → ℝ =>
    vertexWeight d b (β 0 + β 1) * vertexWeight d a (β 2 + β 3))
      (waveOne d ^ 2 * (power d a * power d b)) :=
  ((vertex_value hd ha).vertexD hd hb 0 1 ![2, 3] (by decide)
    (H := fun β : Fin 4 → ℝ => vertexWeight d a (β 2 + β 3)) fun β => rfl).value (by ring)

theorem vertex_mark_valued (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) : Valued (fun x : Fin 3 → ℝ =>
    vertexWeight d a (x 0 + x 1) * markWeight d b (x 2))
      (markOne d * waveOne d * (power d a * power d b)) :=
  ((mark_value hd hb).vertexD hd ha 0 1 ![2] (by decide)
    (H := fun x : Fin 3 → ℝ => markWeight d b (x 2)) fun _ => rfl).value (by ring)

theorem vertex_wave_valued (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) : Valued (fun x : Fin 3 → ℝ =>
    vertexWeight d a (x 0 + x 1) * waveWeight d b (x 2))
      (waveOne d ^ 2 * (power d a * power d b)) :=
  ((wave_value hd hb).vertexD hd ha 0 1 ![2] (by decide)
    (H := fun x : Fin 3 → ℝ => waveWeight d b (x 2)) fun _ => rfl).value (by ring)

theorem mark_vertex_valued (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) : Valued (fun x : Fin 3 → ℝ =>
    vertexWeight d b (x 1 + x 2) * markWeight d a (x 0))
      (markOne d * waveOne d * (power d a * power d b)) :=
  ((mark_value hd ha).vertexD hd hb 1 2 ![0] (by decide)
    (H := fun x : Fin 3 → ℝ => markWeight d a (x 0)) fun _ => rfl).value (by ring)

theorem wave_vertex_valued (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) : Valued (fun x : Fin 3 → ℝ =>
    vertexWeight d b (x 1 + x 2) * waveWeight d a (x 0))
      (waveOne d ^ 2 * (power d a * power d b)) :=
  ((wave_value hd ha).vertexD hd hb 1 2 ![0] (by decide)
    (H := fun x : Fin 3 → ℝ => waveWeight d a (x 0)) fun _ => rfl).value (by ring)

/-! ### Nested loops, integrated one after the other -/

theorem split_power {W Y : ℝ} (hW : 0 < W) (hY : 0 < Y) (d c : ℝ) :
    (W * Y) ^ (-d / 2) * (c / (W ^ 2 * Y)) = c * W ^ (-(d / 2 + 2)) * Y ^ (-(d / 2 + 1)) := by
  rw [Real.mul_rpow hW.le hY.le, neg_div, neg_add, neg_add, Real.rpow_add hW, Real.rpow_add hY,
    Real.rpow_neg_one, Real.rpow_neg hW.le 2, Real.rpow_two]
  field_simp

theorem power_up {x : ℝ} (hx : 0 < x) (d : ℝ) : x * x ^ (1 - (d / 2 + 1)) = power d x := by
  rw [show 1 - (d / 2 + 1) = 1 - d / 2 - 1 by ring, Real.rpow_sub_one hx.ne', power]
  field_simp

theorem subWave_valued (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) :
    Valued (fun x : Fin 3 → ℝ => subWave d a b (x 0 + x 2) (x 1))
      (-waveOne d ^ 2 * (power d a * power d b)) := by
  have h := valued_const ((power_one hb (r := d / 2 + 1) (by linarith)).block
    (power_two ha (r := d / 2 + 2) (by linarith)) ![0, 2] ![(1 : Fin 3)] (by decide))
      (-((d - 2) ^ 2 * (d + 2) / 2) * (a * b))
  refine (valued_congr h fun x hx => ?_).value ?_
  · have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    rw [subWave, split_power (by positivity) (by positivity), Fin.sum_univ_two]
    simp [mul_assoc]
  · rw [show 2 - (d / 2 + 2) = 1 - (d / 2 + 1) by ring, ← power_up ha, ← power_up hb, waveOne,
      show (d / 2 + 2 - 1) * (d / 2 + 2 - 2) = (d + 2) * d / 4 by ring, add_sub_cancel_right]
    have h1 : d ≠ 0 := by linarith
    have h2 : d + 2 ≠ 0 := by linarith
    field_simp
    ring

theorem selfVertex_valued (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) : Valued (fun β : Fin 4 → ℝ =>
    selfVertex d a b (β 0 + β 2 + β 3) (β 1)) (-waveOne d ^ 2 * (power d a * power d b)) := by
  have h := valued_const ((power_one hb (r := d / 2 + 1) (by linarith)).block
    (power_three ha (r := d / 2 + 2) (by linarith)) ![0, 2, 3] ![(1 : Fin 4)] (by decide))
      (-((d - 2) ^ 3 * (d + 2) / 4) * b)
  refine (valued_congr h fun x hx => ?_).value ?_
  · have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    rw [selfVertex, split_power (by positivity) (by positivity), Fin.sum_univ_three]
    simp [mul_assoc]
  · rw [show 3 - (d / 2 + 2) = 1 - d / 2 by ring, ← power_up hb, waveOne,
      show (d / 2 + 2 - 1) * (d / 2 + 2 - 2) * (d / 2 + 2 - 3) = (d + 2) * d * (d - 2) / 8 by ring,
      add_sub_cancel_right]
    change _ = _ * (a ^ (1 - d / 2) * _)
    have h1 : d ≠ 0 := by linarith
    have h2 : d + 2 ≠ 0 := by linarith
    have h3 : d - 2 ≠ 0 := by linarith
    field_simp
    ring

/-! ### In front of the loop with the mass insertion -/

theorem nestedMark_integrable (hd : 2 < d) (hd4 : d < 4) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (nestedMark d a b) (posT 3) := by
  have m := (Electron.merged_weight (f := fun β : Fin 2 → ℝ => ringMark d a b (β 0) (β 1)) (j := 0)
    (ringMark_integrable hd hd4 ha hb).1 2).1
  refine m.congr_fun (fun x _ => ?_) (measurableSet_posT 3)
  simp only [nestedMark_eq]
  simp [merged]
  rfl

/-- The integral `markTotal` is the sum of the integrals of its three weights. -/
theorem markTotal_split (hd : 11 / 3 < d) (hd4 : d < 4) (ha : 0 < a) (hb : 0 < b) :
    markTotal d a b = (∫ x in posT 3, crossedMark d a b x) + (∫ x in posT 3, nestedMark d a b x) +
      ∫ x in posT 3, subMark d a b (x 0 + x 2) (x 1) := by
  have h1 := crossed_integrable hd hd4 ha hb
  have h2 := nestedMark_integrable (by linarith) hd4 ha hb
  have e := integral_add (h1.add h2) (subMark_integral (d := d) (by linarith) ha hb).1
  simp only [Pi.add_apply] at e
  rw [markTotal, e, integral_add h1 h2]

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
