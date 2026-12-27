/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.Interfaces
public import QED.ChainProof.SetAKSKUVBCov
public import QED.ChainProof.SetCKCoordJac

/-!
# A second normalization of the outer Feynman simplex

For a function `g` that is homogeneous of degree `-3`, the integral over the simplex
`y₀ + y₁ + y₂ = 1` equals the integral over `y₀ + y₁ + y₂ / (1 - r) = 1`, for `0 < r < 1`
(`gauge_integral`, `gauge_integrable`). The second normalization is the one in which the squared
photon mass becomes the only variable that is left at fixed weights of the electron lines.

`homogeneous_ksDGA` and `homogeneous_ksDGB` say that the integrands of the two classes of the
two-loop density are homogeneous of degree `-3`.
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS
open QED.Integration.Feynman (simplexSet simplexPoint)
open QED.GradedProof.RPi4 (tiltVec dot_tiltVec)
open QED.ChainProof.SetCK (coordMat det_coordMat coord_hasFDerivAt_mat)

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

/-- The projective change of normalization. -/
def gaugeMap (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := ((1 - p.1 - p.2) / (1 - r * p.1), p.2 / (1 - r * p.1))

theorem measurableSet_tri : MeasurableSet ksUTri := by
  have h : IsOpen ksUTri :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  exact h.measurableSet

variable {r : ℝ}

theorem scale_pos (hr : r ∈ Ioo (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ ksUTri) : 0 < 1 - r * p.1 := by
  obtain ⟨h1, h2, h3⟩ := hp
  nlinarith [hr.1, hr.2, mul_lt_mul_of_pos_right hr.2 h1]

theorem hasFDerivAt_gaugeMap (hr : r ∈ Ioo (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ ksUTri) :
    HasFDerivAt (gaugeMap r)
      (coordMat ((-(1 - r * p.1) + r * (1 - p.1 - p.2)) / (1 - r * p.1) ^ 2) (-1 / (1 - r * p.1))
        (r * p.2 / (1 - r * p.1) ^ 2) (1 / (1 - r * p.1))) p := by
  have h := (scale_pos hr hp).ne'
  have dS : HasDerivAt (fun u : ℝ => 1 - r * u) (-r) p.1 := by
    simpa using ((hasDerivAt_id p.1).const_mul r).const_sub 1
  refine coord_hasFDerivAt_mat (f := fun q : ℝ × ℝ => (1 - q.1 - q.2) / (1 - r * q.1))
    (g := fun q : ℝ × ℝ => q.2 / (1 - r * q.1)) ?_ ?_ ?_ ?_ ?_ ?_
  · fun_prop (disch := exact h)
  · have dN : HasDerivAt (fun u : ℝ => 1 - u - p.2) (-1) p.1 := by
      simpa using ((hasDerivAt_id p.1).const_sub 1).sub_const p.2
    refine (dN.div dS h).congr_deriv ?_
    ring
  · have dN : HasDerivAt (fun u : ℝ => 1 - p.1 - u) (-1) p.2 := by
      simpa using (hasDerivAt_id p.2).const_sub (1 - p.1)
    exact dN.div_const (1 - r * p.1)
  · fun_prop (disch := exact h)
  · refine ((hasDerivAt_const p.1 p.2).div dS h).congr_deriv ?_
    ring
  · exact (hasDerivAt_id p.2).div_const (1 - r * p.1)

theorem injOn_gaugeMap (hr : r ∈ Ioo (0 : ℝ) 1) : InjOn (gaugeMap r) ksUTri := by
  rintro ⟨a, d⟩ hp ⟨a', d'⟩ hp' h
  have h1 := scale_pos hr hp
  have h2 := scale_pos hr hp'
  simp only [gaugeMap, Prod.mk.injEq] at h h1 h2
  obtain ⟨e1, e2⟩ := h
  have e3 : (1 - a) / (1 - r * a) = (1 - a') / (1 - r * a') := by
    have : (1 - a - d) / (1 - r * a) + d / (1 - r * a) =
        (1 - a' - d') / (1 - r * a') + d' / (1 - r * a') := by rw [e1, e2]
    rwa [← add_div, ← add_div, sub_add_cancel, sub_add_cancel] at this
  rw [div_eq_div_iff h1.ne' h2.ne'] at e3
  have ha : a = a' := by
    have : (1 - r) * (a - a') = 0 := by linear_combination -e3
    rcases mul_eq_zero.1 this with h | h
    · linarith [hr.2]
    · linarith
  subst ha
  rw [div_left_inj' h1.ne'] at e2
  rw [e2]

theorem image_gaugeMap (hr : r ∈ Ioo (0 : ℝ) 1) : gaugeMap r '' ksUTri = ksUTri := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨p, hp, h⟩
    have h1 := scale_pos hr hp
    obtain ⟨ha, hd, hs⟩ := hp
    simp only [gaugeMap, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨div_pos (by linarith) h1, div_pos hd h1, ?_⟩
    show _ / _ + _ / _ < (1 : ℝ)
    rw [← add_div, div_lt_one h1]
    nlinarith [mul_lt_mul_of_pos_right hr.2 ha]
  · rintro ⟨hx, hy, hs⟩
    simp only at hx hy hs
    obtain ⟨v, hv⟩ : ∃ v, v = 1 - x - y := ⟨_, rfl⟩
    obtain rfl : x = 1 - v - y := by linarith
    have hv0 : 0 < v := by linarith
    have hN : 0 < 1 - r + r * v := by nlinarith [hr.1, hr.2, mul_pos hr.1 hv0]
    have h1 : 0 < 1 - r := by linarith [hr.2]
    have e : 1 - r * (v / (1 - r + r * v)) = (1 - r) / (1 - r + r * v) := by
      field_simp
      ring
    refine ⟨(v / (1 - r + r * v), y * (1 - r) / (1 - r + r * v)), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact div_pos hv0 hN
    · exact div_pos (mul_pos hy h1) hN
    · show _ / _ + _ / _ < (1 : ℝ)
      rw [← add_div, div_lt_one hN]
      nlinarith
    · simp only [gaugeMap, e, Prod.mk.injEq]
      constructor
      · have e' : 1 - v / (1 - r + r * v) - y * (1 - r) / (1 - r + r * v) =
            (1 - r + r * v - v - y * (1 - r)) / (1 - r + r * v) := by
          rw [sub_div, sub_div, div_self hN.ne']
        rw [e', div_div_div_cancel_right₀ hN.ne', div_eq_iff h1.ne']
        ring
      · field_simp

/-- Homogeneity of degree `-3` on the positive octant. -/
def Homogeneous (g : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ y, (∀ i, 0 < y i) → g (t • y) = (t ^ 3)⁻¹ * g y

theorem gauge_point (hr : r ∈ Ioo (0 : ℝ) 1) {g : (Fin 3 → ℝ) → ℝ} (hg : Homogeneous g)
    {p : ℝ × ℝ} (hp : p ∈ ksUTri) :
    |(coordMat ((-(1 - r * p.1) + r * (1 - p.1 - p.2)) / (1 - r * p.1) ^ 2) (-1 / (1 - r * p.1))
        (r * p.2 / (1 - r * p.1) ^ 2) (1 / (1 - r * p.1))).det| • g (simplexPoint
        ((MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm (gaugeMap r p))) =
      (1 - r) * g ![1 - p.1 - p.2, p.2, (1 - r) * p.1] := by
  have hS := scale_pos hr hp
  have h1 : 0 < 1 - r := by linarith [hr.2]
  obtain ⟨ha, hd, hs⟩ := hp
  have hdet : (coordMat ((-(1 - r * p.1) + r * (1 - p.1 - p.2)) / (1 - r * p.1) ^ 2)
      (-1 / (1 - r * p.1)) (r * p.2 / (1 - r * p.1) ^ 2) (1 / (1 - r * p.1))).det =
      -((1 - r) / (1 - r * p.1) ^ 3) := by
    rw [det_coordMat]
    field_simp
    ring
  have hy : simplexPoint ((MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm
      (gaugeMap r p)) = (1 - r * p.1)⁻¹ • ![1 - p.1 - p.2, p.2, (1 - r) * p.1] := by
    have h : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm (gaugeMap r p) =
        ![(1 - p.1 - p.2) / (1 - r * p.1), p.2 / (1 - r * p.1)] := by
      ext i; fin_cases i <;> rfl
    rw [h, ksD_simplexPoint_two]
    ext i
    fin_cases i
    · simp [div_eq_inv_mul]
    · simp [div_eq_inv_mul]
    · show 1 - (_ / _ + _ / _) = (1 - r * p.1)⁻¹ * ((1 - r) * p.1)
      rw [← add_div, eq_comm, inv_mul_eq_div, eq_sub_iff_add_eq, ← add_div,
        div_eq_one_iff_eq hS.ne']
      ring
  have hpos : ∀ i, 0 < (![1 - p.1 - p.2, p.2, (1 - r) * p.1] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i
    · simp; linarith
    · simpa using hd
    · simpa using mul_pos h1 ha
  rw [hdet, hy, hg _ (inv_pos.2 hS) _ hpos, abs_neg, abs_of_pos (by positivity), smul_eq_mul]
  field_simp

/-- **Integrability in the two normalizations.** -/
theorem gauge_integrable (hr : r ∈ Ioo (0 : ℝ) 1) {g : (Fin 3 → ℝ) → ℝ} (hg : Homogeneous g) :
    IntegrableOn (fun q => g (simplexPoint q)) (simplexSet 2) ↔
      IntegrableOn (fun p : ℝ × ℝ => (1 - r) * g ![1 - p.1 - p.2, p.2, (1 - r) * p.1]) ksUTri := by
  rw [(ksU_simplex_to_tri g).1]
  conv_lhs => rw [← image_gaugeMap hr]
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_tri
    (fun p hp => (hasFDerivAt_gaugeMap hr hp).hasFDerivWithinAt) (injOn_gaugeMap hr)]
  exact integrableOn_congr_fun (fun p hp => gauge_point hr hg hp) measurableSet_tri

/-- **The integral in the two normalizations.** -/
theorem gauge_integral (hr : r ∈ Ioo (0 : ℝ) 1) {g : (Fin 3 → ℝ) → ℝ} (hg : Homogeneous g) :
    ∫ q in simplexSet 2, g (simplexPoint q) =
      ∫ p in ksUTri, (1 - r) * g ![1 - p.1 - p.2, p.2, (1 - r) * p.1] := by
  rw [(ksU_simplex_to_tri g).2]
  conv_lhs => rw [← image_gaugeMap hr]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_tri
    (fun p hp => (hasFDerivAt_gaugeMap hr hp).hasFDerivWithinAt) (injOn_gaugeMap hr)]
  exact setIntegral_congr_fun measurableSet_tri fun p hp => gauge_point hr hg hp

theorem homogeneous_ksDGB {u s : ℝ} (hs : 0 ≤ s) (x : Fin 3 → ℝ) :
    Homogeneous (ksDGB 1 u x s) := by
  intro t ht y hy
  have h2 : s ≤ 2 * Real.sqrt (s + 1) ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]
    linarith
  have hc : Real.sqrt (s + 1) ^ 2 ≠ 0 := by
    rw [Real.sq_sqrt (by linarith)]
    linarith
  have h := ksN_ksNGB_smul 1 u x (tiltVec (Real.sqrt (s + 1)) s) y ht hy
  rw [ksD_ksNGB, ksD_ksNGB, dot_tiltVec h2, ksD_tiltVec_mul] at h
  exact mul_left_cancel₀ hc (by linear_combination h)

theorem homogeneous_ksDGA {u s x : ℝ} : Homogeneous (ksDGA 1 u x s) := by
  intro t ht y hy
  have hS : 0 < y 0 + y 1 + y 2 := by linarith [hy 0, hy 1, hy 2]
  have e0 : t * y 0 + t * y 1 + t * y 2 = t * (y 0 + y 1 + y 2) := by ring
  have e1 : t * y 1 / (t * (y 0 + y 1 + y 2)) = y 1 / (y 0 + y 1 + y 2) :=
    mul_div_mul_left _ _ ht.ne'
  have e2 : t * y 1 * (t * y 0 + t * y 2) * s / (t * (y 0 + y 1 + y 2)) +
      (t * y 0 + t * y 1) * 1 ^ 2 + t * y 2 * (1 ^ 2 / (1 - x) + u / x) =
      t * (y 1 * (y 0 + y 2) * s / (y 0 + y 1 + y 2) + (y 0 + y 1) * 1 ^ 2 +
        y 2 * (1 ^ 2 / (1 - x) + u / x)) := by
    field_simp
  simp only [ksDGA, Pi.smul_apply, smul_eq_mul]
  rw [e0, e1, e2]
  generalize y 1 * (y 0 + y 2) * s / (y 0 + y 1 + y 2) + (y 0 + y 1) * 1 ^ 2 +
        y 2 * (1 ^ 2 / (1 - x) + u / x) = D
  generalize y 1 / (y 0 + y 1 + y 2) = σ
  by_cases hD : D = 0
  · simp [hD]
  · field_simp

end

end QED.FourLoop.DressedLoop.Bridge

end
