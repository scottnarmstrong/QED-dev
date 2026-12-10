/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterRayPolylog
import QED.ThreeLoopE.SetEMastersI4OuterRayEndpoint

/-!
# Set (e), master I₄: rational arguments with unit leading term

The arguments in the linear ray have leading coefficient of absolute
value one. This simplifies their finite parts and gives a common
formula for the ray-word substitutions.
-/

@[expose] public section

open Set Real Filter Topology Polynomial
open QED.Polylog

namespace QED.ThreeLoopE

/-- Finite part of the linear ray dilogarithms at zero. -/
noncomputable def I4RayMonomial.dilogAtZero (m : I4RayMonomial) : ℝ :=
  if 0 < m.order then 0 else if m.order = 0 then π ^ 2 / 6
  else if 0 < m.coefficient then π ^ 2 / 3 else -π ^ 2 / 6

/-- Finite part of the linear ray trilogarithms at zero. -/
noncomputable def I4RayMonomial.trilogAtZero (m : I4RayMonomial) : ℝ :=
  if m.order = 0 then zeta3 else 0

private theorem i4_ray_monomial_unit_log {m : I4RayMonomial}
    (hm : m.coefficient = 1 ∨ m.coefficient = -1) :
    m.coefficient ≠ 0 ∧ log m.coefficient = 0 := by
  rcases hm with hm | hm <;> simp [hm]

private theorem i4_ray_monomial_dilog_unit_expansion (m q : I4RayMonomial)
    (hm : m.coefficient = 1 ∨ m.coefficient = -1)
    (h1 : m.order = 0 → m.coefficient = 1)
    (hq : q.coefficient ≠ 0)
    (hcomp : ∀ x ∈ Ioo 0 1, 1 - m.value x = q.value x) :
    ∃ P : Polynomial ℝ,
      P.coeff 0 = m.dilogAtZero ∧
        I4OuterLogExpansion (𝓝[>] 0) (fun x => i4RealDilog (m.value x)) P := by
  rcases lt_trichotomy m.order 0 with hn | hn | hn
  · obtain ⟨hm0, hmL⟩ := i4_ray_monomial_unit_log hm
    refine ⟨_, ?_, i4_ray_monomial_dilog_large m hn hm0⟩
    simp only [← constantCoeff_apply, map_sub, map_mul, map_pow, map_add]
    simp [I4RayMonomial.dilogAtZero, hn.ne, Int.not_lt.mpr hn.le, hmL]
  · refine ⟨_, ?_, i4_ray_monomial_dilog_one m q hn (h1 hn) hq hcomp⟩
    simp [I4RayMonomial.dilogAtZero, hn]
  · exact ⟨0, by simp [I4RayMonomial.dilogAtZero, hn], i4_ray_monomial_dilog_zero m hn⟩

private theorem i4_ray_monomial_trilog_unit_expansion (m : I4RayMonomial)
    (hm : m.coefficient = 1 ∨ m.coefficient = -1)
    (h1 : m.order = 0 → m.coefficient = 1)
    (hn : m.order < 0 → m.coefficient < 0)
    (hlt : ∀ x ∈ Ioo 0 1, m.value x < 1) :
    ∃ P : Polynomial ℝ,
      P.coeff 0 = m.trilogAtZero ∧
        I4OuterLogExpansion (𝓝[>] 0) (fun x => i4Trilog (m.value x)) P := by
  rcases lt_trichotomy m.order 0 with ho | ho | ho
  · obtain ⟨_, hmL⟩ := i4_ray_monomial_unit_log hm
    refine ⟨_, ?_, i4_ray_monomial_trilog_large_neg m ho (hn ho)⟩
    simp only [← constantCoeff_apply, map_sub, map_mul, map_pow, map_add]
    simp [I4RayMonomial.trilogAtZero, ho.ne, hmL]
  · refine ⟨_, ?_, i4_ray_monomial_trilog_one m ho (h1 ho) hlt⟩
    simp [I4RayMonomial.trilogAtZero, ho]
  · exact ⟨0, by simp [I4RayMonomial.trilogAtZero, ho.ne'], i4_ray_monomial_trilog_zero m ho⟩

theorem i4_ray_monomial_dilog_unit_words (m q : I4RayMonomial)
    (hm : m.coefficient = 1 ∨ m.coefficient = -1)
    (h1 : m.order = 0 → m.coefficient = 1)
    (hq : q.coefficient ≠ 0)
    (hcomp : ∀ x ∈ Ioo 0 1, 1 - m.value x = q.value x) :
    EqOn (fun x => i4RealDilog (m.value x)) (m.dilogWords q m.dilogAtZero).value (Ioo 0 1) := by
  obtain ⟨P, hP, hD⟩ := i4_ray_monomial_dilog_unit_expansion m q hm h1 hq hcomp
  rw [← hP]
  exact i4_ray_monomial_dilog_words m q (i4_ray_monomial_unit_log hm).1 hq hcomp hD

theorem i4_ray_monomial_trilog_unit_words (m q : I4RayMonomial)
    (hm : m.coefficient = 1 ∨ m.coefficient = -1)
    (h1 : m.order = 0 → m.coefficient = 1)
    (hn : m.order < 0 → m.coefficient < 0)
    (hq : 0 < q.coefficient)
    (hcomp : ∀ x ∈ Ioo 0 1, 1 - m.value x = q.value x) :
    EqOn (fun x => i4Trilog (m.value x))
      (m.trilogWords q m.dilogAtZero m.trilogAtZero).value (Ioo 0 1) := by
  have hlt : ∀ x ∈ Ioo 0 1, m.value x < 1 := fun x hx =>
    sub_pos.mp (hcomp x hx ▸ i4_ray_monomial_pos q hq hx)
  obtain ⟨P, hP, hD⟩ := i4_ray_monomial_dilog_unit_expansion m q hm h1 hq.ne' hcomp
  obtain ⟨Q, hQ, hT⟩ := i4_ray_monomial_trilog_unit_expansion m hm h1 hn hlt
  rw [← hP, ← hQ]
  exact i4_ray_monomial_trilog_words m q (i4_ray_monomial_unit_log hm).1 hq.ne' hcomp hlt hD hT

end QED.ThreeLoopE

end
