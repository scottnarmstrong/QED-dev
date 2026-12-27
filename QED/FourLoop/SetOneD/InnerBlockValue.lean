/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerBlocks
public import QED.FourLoop.SetOneD.InnerValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integrals of the weights of the inner loops with both photons

For every weight of an inner loop that contains both photons: it is integrable over the parameters
of its lines, with the given integral (`Valued`). The weights of the self-energies have three lines,
those of the vertices four, since the vertex divides one line. The integrals of the vertices in the
lines of the crossed and of the nested self-energy are named and not computed (`endValue`,
`midValue`, `outerValue`, `innerValue`); by the Ward identities they cancel in the sum of the
subtraction terms.
-/

@[expose] public section

open MeasureTheory Set Filter
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open scoped Topology

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-- The integral of a vertex in the first line of the crossed self-energy. -/
def endValue (a b : ℝ) : ℝ := ∫ x in posT 3, x 0 * endVertex a b x

/-- The integral of a vertex in the middle line of the crossed self-energy. -/
def midValue (a b : ℝ) : ℝ := ∫ x in posT 3, x 1 * midVertex a b x

/-- The integral of a vertex in the first outer line of the nested self-energy. -/
def outerValue (a b : ℝ) : ℝ := ∫ x in posT 3, x 0 * outerVertex a b (x 0 + x 2) (x 1)

/-- The integral of a vertex in the inner line of the nested self-energy. -/
def innerValue (a b : ℝ) : ℝ := ∫ x in posT 3, x 1 * innerVertex a b (x 0 + x 2) (x 1)

/-- The integral of `crossedWave`. -/
def crossedWaveValue (a b : ℝ) : ℝ := ∫ x in posT 3, crossedWave a b x

/-- The integral of `nestedWave`. -/
def nestedWaveValue (a b : ℝ) : ℝ := ∫ x in posT 3, nestedWave a b x

variable {a b : ℝ}

/-! ### Vertices -/

theorem merged_first (β : Fin 4 → ℝ) : merged 3 0 β = ![β 0 + β 3, β 1, β 2] := by
  funext i
  fin_cases i <;> simp [merged] <;> rfl

theorem merged_middle (β : Fin 4 → ℝ) : merged 3 1 β = ![β 0, β 1 + β 3, β 2] := by
  funext i
  fin_cases i <;> simp [merged] <;> rfl

/-- A line that is divided by a vertex. -/
theorem divided {j : Fin 3} {f : (Fin 3 → ℝ) → ℝ} (h : IntegrableOn (fun x => x j * f x) (posT 3)) :
    Valued (fun β => f (merged 3 j β)) (∫ x in posT 3, x j * f x) := merged_weight h 3

theorem end_valued (ha : 0 < a) (hb : 0 < b) :
    Valued (fun β : Fin 4 → ℝ => endVertex a b ![β 0 + β 3, β 1, β 2]) (endValue a b) :=
  (divided (crossed_first ha hb)).congr fun β => by rw [merged_first]

theorem mid_valued (ha : 0 < a) (hb : 0 < b) :
    Valued (fun β : Fin 4 → ℝ => midVertex a b ![β 0, β 1 + β 3, β 2]) (midValue a b) :=
  (divided (crossed_second ha hb)).congr fun β => by rw [merged_middle]

theorem outer_valued (ha : 0 < a) (hb : 0 < b) :
    Valued (fun β : Fin 4 → ℝ => outerVertex a b (β 0 + β 2 + β 3) (β 1)) (outerValue a b) :=
  (divided (f := fun x => outerVertex a b (x 0 + x 2) (x 1)) (nested_first ha hb)).congr
    fun β => by
      rw [merged_first]
      exact congrArg (fun w => outerVertex a b w (β 1)) (add_right_comm _ _ _)

theorem inner_valued (ha : 0 < a) (hb : 0 < b) :
    Valued (fun β : Fin 4 → ℝ => innerVertex a b (β 0 + β 2) (β 1 + β 3)) (innerValue a b) :=
  (divided (f := fun x => innerVertex a b (x 0 + x 2) (x 1)) (nested_second ha hb)).congr
    fun β => by
      rw [merged_middle]
      rfl

theorem vertices_valued (ha : 0 < a) (hb : 0 < b) : Valued (fun β : Fin 4 → ℝ =>
    vertexWeight b (β 0 + β 1) * vertexWeight a (β 2 + β 3)) (1 / (a * b)) :=
  (((Valued.of_integrable (verBlock_integral ha).1).vertex hb 0 1 ![2, 3] (by decide)
    (H := fun β : Fin 4 → ℝ => vertexWeight a (β 2 + β 3)) fun β => rfl).value (by
      rw [(verBlock_integral ha).2]
      field_simp))

/-! ### Nested loops, integrated one after the other -/

/-- A product of powers of the two loops. -/
theorem powers_first (ha : 0 < a) (hb : 0 < b) : Valued (fun x : Fin 3 → ℝ =>
    -12 * a * b / ((b + x 1) ^ 3 * (a + (x 0 + x 2)) ^ 4)) (-1 / (a * b)) := by
  have hi : IntegrableOn (fun x : Fin 3 → ℝ =>
      -12 * a * b / ((b + x 1) ^ 3 * (a + (x 0 + x 2)) ^ 4)) (posT 3) := by
    refine nested_dom ha hb (by fun_prop) (C := 12) (by norm_num) fun x hx => ?_
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have hW : 0 < a + x 0 + x 2 := by positivity
    have hY : 0 < b + x 1 := by positivity
    rw [← add_assoc a, show -12 * a * b = -(12 * a * b) by ring, neg_div, abs_neg,
      abs_of_pos (by positivity)]
    calc _ ≤ 12 * (a + x 0 + x 2) * (b + x 1) / ((b + x 1) ^ 3 * (a + x 0 + x 2) ^ 4) := by
          gcongr <;> linarith
      _ = _ := by field_simp
  refine ⟨hi, ?_⟩
  rw [integral_three 1 hi
    (f := fun z => -12 * a * b / ((b + z.2) ^ 3 * (a + (z.1.1 + z.1.2)) ^ 4)) (fun _ => rfl)
    (P := fun z r => 6 * a * b / (a + (z.1 + z.2)) ^ 4 * (b + 1 * r)⁻¹ ^ 2)
    (Q := fun s r => 2 * a / b * (a + s + 1 * r)⁻¹ ^ 3)
    (R := fun r => a / b * (a + 1 * r)⁻¹ ^ 2) (fun s t hs ht => ⟨fun r hr => ?_, ?_⟩)
    (fun s hs => ⟨fun r hr => ?_, ?_⟩) ⟨fun r hr => ?_, ?_⟩]
  · field_simp
    ring
  · simpa using ((linear_inv_tendsto (p := a) one_pos).pow 2).const_mul (a / b)
  · have h : 0 < b + 1 * r := by positivity
    refine (((linear_inv_hasDerivAt h.ne').fun_pow 2).const_mul _).congr_deriv ?_
    simp only [one_mul] at h ⊢
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  · simpa using ((linear_inv_tendsto (p := b) one_pos).pow 2).const_mul
      (6 * a * b / (a + (s + t)) ^ 4)
  · have h : 0 < a + s + 1 * r := by positivity
    refine (((linear_inv_hasDerivAt h.ne').fun_pow 3).const_mul _).congr_deriv ?_
    simp only [one_mul] at h ⊢
    simp only [Nat.cast_ofNat, Nat.reduceSub, add_zero, ← add_assoc]
    field_simp
    ring
  · simpa using ((linear_inv_tendsto (p := a + s) one_pos).pow 3).const_mul (2 * a / b)
  · have h : 0 < a + 1 * r := by positivity
    refine (((linear_inv_hasDerivAt h.ne').fun_pow 2).const_mul _).congr_deriv ?_
    simp only [one_mul] at h ⊢
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, add_zero]
    field_simp

theorem innerWave_valued (ha : 0 < a) (hb : 0 < b) :
    Valued (fun x : Fin 3 → ℝ => innerWave a b (x 0 + x 2) (x 1)) (-1 / (a * b)) :=
  powers_first ha hb

theorem powers_second (ha : 0 < a) (hb : 0 < b) : Valued (fun x : Fin 3 → ℝ =>
    -32 * x 1 / ((b + x 1) ^ 3 * (a + (x 0 + x 2)) ^ 3)) (-8 / (a * b)) := by
  have hi : IntegrableOn (fun x : Fin 3 → ℝ =>
      -32 * x 1 / ((b + x 1) ^ 3 * (a + (x 0 + x 2)) ^ 3)) (posT 3) := by
    refine nested_dom ha hb (by fun_prop) (C := 32) (by norm_num) fun x hx => ?_
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have hW : 0 < a + x 0 + x 2 := by positivity
    have hY : 0 < b + x 1 := by positivity
    rw [← add_assoc a, show -32 * x 1 = -(32 * x 1) by ring, neg_div, abs_neg,
      abs_of_pos (by positivity)]
    calc _ ≤ 32 * (b + x 1) / ((b + x 1) ^ 3 * (a + x 0 + x 2) ^ 3) := by
          gcongr
          linarith
      _ = _ := by field_simp
  refine ⟨hi, ?_⟩
  rw [integral_three 1 hi
    (f := fun z => -32 * z.2 / ((b + z.2) ^ 3 * (a + (z.1.1 + z.1.2)) ^ 3)) (fun _ => rfl)
    (P := fun z r => 32 / (a + (z.1 + z.2)) ^ 3 * (b + 1 * r)⁻¹ -
      16 * b / (a + (z.1 + z.2)) ^ 3 * (b + 1 * r)⁻¹ ^ 2)
    (Q := fun s r => 8 / b * (a + s + 1 * r)⁻¹ ^ 2)
    (R := fun r => 8 / b * (a + 1 * r)⁻¹) (fun s t hs ht => ⟨fun r hr => ?_, ?_⟩)
    (fun s hs => ⟨fun r hr => ?_, ?_⟩) ⟨fun r hr => ?_, ?_⟩]
  · field_simp
    ring
  · simpa using (linear_inv_tendsto (p := a) one_pos).const_mul (8 / b)
  · have h : 0 < b + 1 * r := by positivity
    have h1 := linear_inv_hasDerivAt h.ne'
    refine ((h1.const_mul _).sub ((h1.fun_pow 2).const_mul _)).congr_deriv ?_
    simp only [one_mul] at h ⊢
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  · have h1 := linear_inv_tendsto (p := b) one_pos
    simpa using (h1.const_mul (32 / (a + (s + t)) ^ 3)).sub
      ((h1.pow 2).const_mul (16 * b / (a + (s + t)) ^ 3))
  · have h : 0 < a + s + 1 * r := by positivity
    refine (((linear_inv_hasDerivAt h.ne').fun_pow 2).const_mul _).congr_deriv ?_
    simp only [one_mul] at h ⊢
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, add_zero, ← add_assoc]
    field_simp
    ring
  · simpa using ((linear_inv_tendsto (p := a + s) one_pos).pow 2).const_mul (8 / b)
  · have h : 0 < a + 1 * r := by positivity
    refine ((linear_inv_hasDerivAt h.ne').const_mul _).congr_deriv ?_
    simp only [one_mul] at h ⊢
    simp only [add_zero]
    field_simp

theorem innerMark_valued (ha : 0 < a) (hb : 0 < b) :
    Valued (fun x : Fin 3 → ℝ => innerMark a b (x 0 + x 2) (x 1)) (-9 / (a * b)) :=
  (((powers_second ha hb).add (powers_first ha hb)).congr fun x => by
    rw [innerMark]
    ring).value (by ring)

/-- A vertex in an outer line, from the subtraction of the inner self-energy. -/
theorem self_first (ha : 0 < a) (hb : 0 < b) : Valued (fun x : Fin 3 → ℝ =>
    x 0 * selfVertex a b (x 0 + x 2) (x 1)) (-1 / (a * b)) := by
  have hi : IntegrableOn (fun x : Fin 3 → ℝ => x 0 * selfVertex a b (x 0 + x 2) (x 1))
      (posT 3) := by
    refine nested_dom ha hb (by unfold selfVertex; fun_prop) (C := 12) (by norm_num)
      fun x hx => ?_
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have hW : 0 < a + x 0 + x 2 := by positivity
    have hY : 0 < b + x 1 := by positivity
    rw [selfVertex, ← add_assoc a, show -12 * b = -(12 * b) by ring, neg_div, mul_neg, abs_neg,
      abs_of_pos (by positivity)]
    calc _ ≤ (a + x 0 + x 2) *
          (12 * (b + x 1) / ((b + x 1) ^ 3 * (a + x 0 + x 2) ^ 4)) := by
          gcongr <;> linarith
      _ = _ := by field_simp
  refine ⟨hi, ?_⟩
  rw [integral_three 1 hi
    (f := fun z => z.1.1 * (-12 * b / ((b + z.2) ^ 3 * (a + (z.1.1 + z.1.2)) ^ 4)))
    (fun _ => rfl)
    (P := fun z r => 6 * b * z.1 / (a + (z.1 + z.2)) ^ 4 * (b + 1 * r)⁻¹ ^ 2)
    (Q := fun s r => 2 * s / b * (a + s + 1 * r)⁻¹ ^ 3)
    (R := fun r => 2 / b * (a + 1 * r)⁻¹ - a / b * (a + 1 * r)⁻¹ ^ 2)
    (fun s t hs ht => ⟨fun r hr => ?_, ?_⟩)
    (fun s hs => ⟨fun r hr => ?_, ?_⟩) ⟨fun r hr => ?_, ?_⟩]
  · field_simp
    ring
  · have h1 := linear_inv_tendsto (p := a) one_pos
    simpa using (h1.const_mul (2 / b)).sub ((h1.pow 2).const_mul (a / b))
  · have h : 0 < b + 1 * r := by positivity
    refine (((linear_inv_hasDerivAt h.ne').fun_pow 2).const_mul _).congr_deriv ?_
    simp only [one_mul] at h ⊢
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  · simpa using ((linear_inv_tendsto (p := b) one_pos).pow 2).const_mul
      (6 * b * s / (a + (s + t)) ^ 4)
  · have h : 0 < a + s + 1 * r := by positivity
    refine (((linear_inv_hasDerivAt h.ne').fun_pow 3).const_mul _).congr_deriv ?_
    simp only [one_mul] at h ⊢
    simp only [Nat.cast_ofNat, Nat.reduceSub, add_zero, ← add_assoc]
    field_simp
    ring
  · simpa using ((linear_inv_tendsto (p := a + s) one_pos).pow 3).const_mul (2 * s / b)
  · have h : 0 < a + 1 * r := by positivity
    have h1 := linear_inv_hasDerivAt h.ne'
    refine ((h1.const_mul _).sub ((h1.fun_pow 2).const_mul _)).congr_deriv ?_
    simp only [one_mul] at h ⊢
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, add_zero]
    field_simp
    ring

theorem selfVertex_valued (ha : 0 < a) (hb : 0 < b) : Valued (fun β : Fin 4 → ℝ =>
    selfVertex a b (β 0 + β 2 + β 3) (β 1)) (-1 / (a * b)) :=
  ((divided (f := fun x => selfVertex a b (x 0 + x 2) (x 1)) (self_first ha hb).1).congr
    fun β => by
      rw [merged_first]
      exact congrArg (fun w => selfVertex a b w (β 1)) (add_right_comm _ _ _)).value
        (self_first ha hb).2

/-! ### One loop next to the other -/

theorem vertex_mark_valued (ha : 0 < a) (hb : 0 < b) : Valued (fun x : Fin 3 → ℝ =>
    vertexWeight a (x 0 + x 1) * markWeight b (x 2)) (-3 / (a * b)) :=
  ((Valued.of_integrable (markBlock_integral hb).1).vertex ha 0 1 ![2] (by decide)
    (H := fun x : Fin 3 → ℝ => markWeight b (x 2)) fun _ => rfl).value (by
      rw [(markBlock_integral hb).2]
      field_simp)

theorem vertex_wave_valued (ha : 0 < a) (hb : 0 < b) : Valued (fun x : Fin 3 → ℝ =>
    vertexWeight a (x 0 + x 1) * waveWeight b (x 2)) (1 / (a * b)) :=
  ((Valued.of_integrable (waveBlock_integral hb).1).vertex ha 0 1 ![2] (by decide)
    (H := fun x : Fin 3 → ℝ => waveWeight b (x 2)) fun _ => rfl).value (by
      rw [(waveBlock_integral hb).2]
      field_simp)

theorem mark_vertex_valued (ha : 0 < a) (hb : 0 < b) : Valued (fun x : Fin 3 → ℝ =>
    vertexWeight b (x 1 + x 2) * markWeight a (x 0)) (-3 / (a * b)) :=
  ((Valued.of_integrable (markBlock_integral ha).1).vertex hb 1 2 ![0] (by decide)
    (H := fun x : Fin 3 → ℝ => markWeight a (x 0)) fun _ => rfl).value (by
      rw [(markBlock_integral ha).2]
      field_simp)

theorem wave_vertex_valued (ha : 0 < a) (hb : 0 < b) : Valued (fun x : Fin 3 → ℝ =>
    vertexWeight b (x 1 + x 2) * waveWeight a (x 0)) (1 / (a * b)) :=
  ((Valued.of_integrable (waveBlock_integral ha).1).vertex hb 1 2 ![0] (by decide)
    (H := fun x : Fin 3 → ℝ => waveWeight a (x 0)) fun _ => rfl).value (by
      rw [(waveBlock_integral ha).2]
      field_simp)

end

end QED.FourLoop.QuenchedLoop.Electron
