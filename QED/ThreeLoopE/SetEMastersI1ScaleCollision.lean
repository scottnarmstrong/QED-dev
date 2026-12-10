/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ScaleChart
public import QED.ThreeLoopE.SetEMastersI1ShapePeriod

/-!
# Collisions at a fixed electron shape

One possible coincidence polynomial never vanishes at positive scale.
The other is a scale times a nonzero affine polynomial, so at most one
positive scale can have coincident photon poles.
-/

public section

open Set

namespace QED.ThreeLoopE

private noncomputable def i1ScaleFractionAt (w u v : ℝ) : ℝ := (w^2-v^2)/(u^2-v^2)

private noncomputable def i1ScaleAmplitudes (r u v : ℝ) : Fin 4 → ℝ :=
  ![r*(1+u)/2, (1-r)*(1+v)/2, r*(1-u)/2, (1-r)*(1-v)/2]

private theorem i1ScaleUnitPoint_eq (s w u v : ℝ) :
    i1ScaleUnitPoint s w u v =
      i1UnitElectronSection (s • i1ScaleAmplitudes (i1ScaleFractionAt w u v) u v) := by
  funext i
  fin_cases i <;>
    simp [i1ScaleUnitPoint, i1PairRadialMap, i1SquareFractionMap, i1SquareFraction,
      i1ScaleFractionAt, i1ScaleAmplitudes] <;> ring_nf

private theorem i1ScaleCollision_A (s w u v : ℝ) :
    i1LastCollisionA (i1ScaleUnitPoint s w u v) =
      let a := i1ScaleAmplitudes (i1ScaleFractionAt w u v) u v
      s * ((a 0-a 3) + s*(a 0*a 2-a 1*a 3)) := by
  rw [i1ScaleUnitPoint_eq]
  simp [i1LastCollisionA, i1UnitElectronSection]
  ring

private theorem i1ScaleCollision_B (s w u v : ℝ) :
    i1LastCollisionB (i1ScaleUnitPoint s w u v) =
      let r := i1ScaleFractionAt w u v
      s^2*r*(1-r)*(u-v)/2 := by
  rw [i1ScaleUnitPoint_eq]
  simp [i1LastCollisionB, i1UnitElectronSection, i1ScaleAmplitudes]
  ring

private theorem i1ScaleAtom_pos {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (i : Fin 30) (hi : i ≠ 21) (hj : i ≠ 22) : 0 < i1ScaleAtom y i := by
  fin_cases i <;> (try contradiction) <;> simp [i1ScaleAtom] <;> positivity

/-- All positive scales other than one candidate have a nonvanishing affine alphabet. -/
theorem exists_i1ScaleAtom_exception {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox) :
    ∃ t : ℝ, ∀ s : ℝ, 0 < s → s ≠ t →
      let y := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
      (∀ i : Fin 5, 0 < y (Fin.castLE (by decide : 5 ≤ 8) i)) ∧ ∀ i, i1ScaleAtom y i ≠ 0 := by
  have hh : 0 < w 0 ∧ w 1^2 ≠ w 2^2 ∧
      (i1ScaleFractionAt (w 0) (w 1) (w 2)) ∈ Ioo (0 : ℝ) 1 ∧
      w 1 ∈ Ioo (-1 : ℝ) 1 ∧ w 2 ∈ Ioo (-1 : ℝ) 1 := by
    have H : 0 < w 0 ∧ w 1^2 ≠ w 2^2 ∧ 0 < (1 : ℝ) ∧
        (i1ScaleFractionAt (w 0) (w 1) (w 2)) ∈ Ioo (0 : ℝ) 1 ∧
        w 1 ∈ Ioo (-1 : ℝ) 1 ∧ w 2 ∈ Ioo (-1 : ℝ) 1 := hw
    exact ⟨H.1, H.2.1, H.2.2.2⟩
  obtain ⟨_, huv, ⟨hr, hr'⟩, ⟨hu, hu'⟩, ⟨hv, hv'⟩⟩ := hh
  let r := i1ScaleFractionAt (w 0) (w 1) (w 2)
  change 0 < r at hr
  change r < 1 at hr'
  set a := i1ScaleAmplitudes r (w 1) (w 2)
  have hr1 : 0 < 1-r := sub_pos.mpr hr'
  have hu1 : 0 < 1+w 1 := by linarith
  have hu2 : 0 < 1-w 1 := by linarith
  have hv1 : 0 < 1+w 2 := by linarith
  have hv2 : 0 < 1-w 2 := by linarith
  have ha (i : Fin 4) : 0 < a i := by
    fin_cases i <;> simp [a, i1ScaleAmplitudes] <;> positivity
  have hs₁ : a 0+a 2 = r := by simp [a, i1ScaleAmplitudes]; ring
  have hs₂ : a 1+a 3 = 1-r := by simp [a, i1ScaleAmplitudes]; ring
  have hd₁ : a 0-a 2 = r*w 1 := by simp [a, i1ScaleAmplitudes]; ring
  have hd₂ : a 1-a 3 = (1-r)*w 2 := by simp [a, i1ScaleAmplitudes]; ring
  have hnon : a 0*a 2-a 1*a 3 = 0 → a 0-a 3 ≠ 0 := by
    intro he hf
    have h1 : a 0 = a 3 := sub_eq_zero.mp hf
    have h2 : a 2 = a 1 := by
      have hh : a 0 * a 2 = a 0 * a 1 := by
        linear_combination he - a 1*h1
      exact mul_left_cancel₀ (ha 0).ne' hh
    have hhalf : r = 1/2 := by linarith [hs₁, hs₂]
    rw [hhalf] at hd₁ hd₂
    have hneg : w 1 = -(w 2) := by linarith [hd₁, hd₂]
    apply huv
    rw [hneg, neg_sq]
  let α := a 0-a 3
  let β := a 0*a 2-a 1*a 3
  refine ⟨-α/β, fun s hs hst => ?_⟩
  rw [i1ScaleUnitPoint_eq]
  have hpoint : ∀ i : Fin 4, 0 < (s • a) i := fun i =>
    mul_pos hs (ha i)
  have hy (i : Fin 5) :
      0 < i1UnitElectronSection (s • a) (Fin.castLE (by decide : 5 ≤ 8) i) := by
    fin_cases i
    · exact hpoint 0
    · exact hpoint 1
    · exact zero_lt_one
    · exact hpoint 2
    · exact hpoint 3
  refine ⟨hy, fun i => ?_⟩
  by_cases hi : i = 21
  · subst i
    change i1LastCollisionA (i1UnitElectronSection (s • a)) ≠ 0
    rw [← i1ScaleUnitPoint_eq, i1ScaleCollision_A]
    change s * (α+s*β) ≠ 0
    refine mul_ne_zero hs.ne' ?_
    intro hzero
    by_cases hβ : β = 0
    · apply hnon hβ
      simpa only [hβ, mul_zero, add_zero, α] using hzero
    · apply hst
      exact (eq_div_iff hβ).2 (by linarith)
  by_cases hj : i = 22
  · subst i
    change i1LastCollisionB (i1UnitElectronSection (s • a)) ≠ 0
    rw [← i1ScaleUnitPoint_eq, i1ScaleCollision_B]
    have huw : w 1 - w 2 ≠ 0 := by
      intro h
      exact huv (congrArg (fun z : ℝ => z^2) (sub_eq_zero.mp h))
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ hs.ne') hr.ne') hr1.ne') huw) (by norm_num)

  · exact (i1ScaleAtom_pos (hy 0) (hy 1) (hy 2) (hy 3) (hy 4) i hi hj).ne'

/-- All positive scales other than a single candidate have distinct photon poles. -/
theorem exists_i1Scale_poleException {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox) :
    ∃ t : ℝ, ∀ s : ℝ, 0 < s → s ≠ t →
      Function.Injective (i1LastRoot (i1ScaleUnitPoint s (w 0) (w 1) (w 2))) := by
  obtain ⟨t, h⟩ := exists_i1ScaleAtom_exception hw
  refine ⟨t, fun s hs hst => ?_⟩
  obtain ⟨hy, hz⟩ := h s hs hst
  exact i1LastRoot_injective (hy 0) (hy 1) (hy 2) (hy 3) (hy 4) (hz 21) (hz 22)

end QED.ThreeLoopE
