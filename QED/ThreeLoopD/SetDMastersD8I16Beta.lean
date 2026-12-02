/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I16Poly
import QED.DimReg.BetaPrimeNested
import QED.DimReg.ThreeLoopVal8Dirichlet

/-!
# Four Beta integrals on the I₁₆ face

Integrate the two photon parameters first, then the on-shell line and
the tadpole. The exponents in this evaluation are independent complex
parameters, so the Beta conditions can hold on the shifted contour.
-/

public section

open Complex MeasureTheory Set QED.DimReg QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD

private theorem i16Fiber {N : ℕ} {a b : ℂ} {f : (Fin (N + 1) → ℝ) → ℂ}
    {g A : (Fin N → ℝ) → ℂ} {c : (Fin N → ℝ) → ℝ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hf : Measurable f)
    (hc : ∀ x ∈ posOrthant N, 0 < c x)
    (hF : ∀ t : ℝ, 0 < t → ∀ x ∈ posOrthant N,
      f (Fin.snoc x t) = A x * betaPrimeIntegrand a b (c x) t)
    (hg : ∀ x ∈ posOrthant N, A x * ((c x : ℝ) : ℂ) ^ (-a) = g x)
    (hI : IntegrableOn g (posOrthant N)) :
    IntegrableOn f (posOrthant (N + 1)) ∧
      (∫ x in posOrthant (N + 1), f x) =
        (∫ x in posOrthant N, g x) * (Gamma a * Gamma b / Gamma (a + b)) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × (Fin N → ℝ) => f (Fin.snoc z.2 z.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (posOrthant N))) :=
    (hf.comp (measurable_snoc_swap N)).aestronglyMeasurable
  have hi := hI.congr_fun (fun x hx => (hg x hx).symm) (measurableSet_posOrthant N)
  refine ⟨integrableOn_posOrthant_snoc.mpr
    (integrableOn_prod_betaPrime (measurableSet_posOrthant N) ha hb hm hc hF hi), ?_⟩
  rw [setIntegral_posOrthant_snoc,
    integral_prod_betaPrime (measurableSet_posOrthant N) ha hb hm hc hF hi,
    setIntegral_congr_fun (measurableSet_posOrthant N) hg]

private def i16K (t : ℝ) : ℝ := 1 + t

private def i16P (t z : ℝ) : ℝ := z * (i16K t + z)

private theorem i16K_pos {t : ℝ} (ht : 0 < t) : 0 < i16K t := by
  unfold i16K
  positivity

private theorem i16P_pos {t z : ℝ} (ht : 0 < t) (hz : 0 < z) : 0 < i16P t z := by
  unfold i16P
  have := i16K_pos ht
  positivity

private noncomputable def i16Base3 (E C B D : ℂ) (x : Fin 3 → ℝ) : ℂ :=
  (x 0 : ℂ) ^ (E - 1) * (x 1 : ℂ) ^ (C - 1) * (x 2 : ℂ) ^ (B - 1) *
    ((x 0 * (x 2 * i16P (x 0) (x 1)) : ℝ) : ℂ) ^ (-D)

private noncomputable def i16Scale3 (x : Fin 3 → ℝ) : ℝ :=
  (x 2 * i16K (x 0) + i16P (x 0) (x 1)) / (x 2 * i16P (x 0) (x 1))

private noncomputable def i16Base2 (E C D : ℂ) (x : Fin 2 → ℝ) : ℂ :=
  (x 0 : ℂ) ^ (E - D - 1) * (x 1 : ℂ) ^ (C - 1) *
    (i16P (x 0) (x 1) : ℂ) ^ (-D)

private noncomputable def i16Scale2 (x : Fin 2 → ℝ) : ℝ :=
  i16K (x 0) / i16P (x 0) (x 1)

private noncomputable def i16Base1 (E D : ℂ) (x : Fin 1 → ℝ) : ℂ :=
  (x 0 : ℂ) ^ (E - D - 1) * (i16K (x 0) : ℂ) ^ (-D)

private noncomputable def i16Scale1 (x : Fin 1 → ℝ) : ℝ := (i16K (x 0))⁻¹

private theorem i16LP_snoc (E C B A D : ℂ) {u : ℝ} (hu : 0 < u)
    {x : Fin 3 → ℝ} (hx : x ∈ posOrthant 3) :
    lpIntegrand d8I16Poly ![E, C, B, A] (2 * D) (Fin.snoc x u) =
      i16Base3 E C B D x * betaPrimeIntegrand A (D - A) (i16Scale3 x) u := by
  have h := mem_posOrthant.mp hx
  have ht := h 0
  have hy := h 2
  have hp := i16P_pos ht (h 1)
  have hk := i16K_pos ht
  have hpoly : d8I16Poly (Fin.snoc x u) =
      (x 0 * (x 2 * i16P (x 0) (x 1))) * (1 + i16Scale3 x * u) := by
    change x 0 * (x 1 * (1 + x 0 + x 1) * (x 2 + u) + (1 + x 0) * x 2 * u) = _
    unfold i16Scale3
    field_simp [hy.ne', hp.ne']
    unfold i16P i16K
    ring
  have hs : 0 < i16Scale3 x := by unfold i16Scale3; positivity
  unfold lpIntegrand betaPrimeIntegrand i16Base3
  rw [hpoly, show 2 * D / 2 = D by ring, cpow_ofReal_mul (by positivity) (by positivity),
    show A + (D - A) = D by ring]
  simp only [Fin.prod_univ_four]
  change ((x 0 : ℂ) ^ (E - 1) * (x 1 : ℂ) ^ (C - 1) *
    (x 2 : ℂ) ^ (B - 1) * (u : ℂ) ^ (A - 1)) * (_ * _) = _
  ring

private theorem i16Base3_snoc (E C B A D : ℂ) {y : ℝ} (hy : 0 < y)
    {x : Fin 2 → ℝ} (hx : x ∈ posOrthant 2) :
    i16Base3 E C B D (Fin.snoc x y) *
      (i16Scale3 (Fin.snoc x y) : ℂ) ^ (-A) =
      i16Base2 E C D x * betaPrimeIntegrand (A + B - D) (D - B) (i16Scale2 x) y := by
  let t := x 0
  let z := x 1
  let p := i16P t z
  let k := i16K t
  have ht : 0 < t := mem_posOrthant.mp hx 0
  have hz : 0 < z := mem_posOrthant.mp hx 1
  have hp : 0 < p := i16P_pos ht hz
  have hk : 0 < k := i16K_pos ht
  have he : (y * k + p) / (y * p) = (1 + k / p * y) / y := by
    field_simp [hy.ne', hp.ne']
    ring
  have ha (r : ℝ) (hr : 0 < r) (a b : ℂ) :
      (r : ℂ) ^ a * (r : ℂ) ^ b = (r : ℂ) ^ (a + b) :=
    (cpow_add _ _ (ofReal_ne_zero.mpr hr.ne')).symm
  change _ * ((t * (y * p) : ℝ) : ℂ) ^ (-D) *
      (((y * k + p) / (y * p) : ℝ) : ℂ) ^ (-A) =
    ((t : ℂ) ^ (E - D - 1) * (z : ℂ) ^ (C - 1) * (p : ℂ) ^ (-D)) *
      ((y : ℂ) ^ (A + B - D - 1) * ((1 + k / p * y : ℝ) : ℂ) ^ (-(A + B - D + (D - B))))
  rw [he, div_eq_mul_inv, ofReal_mul_inv_cpow (by positivity) hy, neg_neg,
    cpow_ofReal_mul ht.le (by positivity), cpow_ofReal_mul hy.le hp.le,
    show A + B - D + (D - B) = A by ring]
  have hT : (t : ℂ) ^ (E - 1) * (t : ℂ) ^ (-D) = (t : ℂ) ^ (E - D - 1) := by
    rw [ha _ ht]; congr 1; ring
  have hY : (y : ℂ) ^ (B - 1) * (y : ℂ) ^ (-D) * (y : ℂ) ^ A =
      (y : ℂ) ^ (A + B - D - 1) := by
    rw [ha _ hy, ha _ hy]; congr 1; ring
  change ((t : ℂ) ^ (E - 1) * (z : ℂ) ^ (C - 1) * (y : ℂ) ^ (B - 1)) * _ * _ = _
  rw [← hT, ← hY]
  ring

private theorem i16Base2_snoc (E C D M : ℂ) {z : ℝ} (hz : 0 < z)
    {x : Fin 1 → ℝ} (hx : x ∈ posOrthant 1) :
    i16Base2 E C D (Fin.snoc x z) * (i16Scale2 (Fin.snoc x z) : ℂ) ^ (-M) =
      i16Base1 E D x *
        betaPrimeIntegrand (C - (D - M)) (2 * (D - M) - C) (i16Scale1 x) z := by
  let t := x 0
  let k := i16K t
  let p := i16P t z
  have ht : 0 < t := mem_posOrthant.mp hx 0
  have hp : 0 < p := i16P_pos ht hz
  have hk : 0 < k := i16K_pos ht
  have he : k / p = (z * (1 + k⁻¹ * z))⁻¹ := by
    change k / (z * (k + z)) = _
    field_simp [hk.ne', hz.ne', (add_pos hk hz).ne',
      (show 0 < 1 + k⁻¹ * z by positivity).ne']
  have hP : p = z * k * (1 + k⁻¹ * z) := by
    change z * (k + z) = _
    field_simp [hk.ne']
  change (t : ℂ) ^ (E - D - 1) * (z : ℂ) ^ (C - 1) * (p : ℂ) ^ (-D) *
      ((k / p : ℝ) : ℂ) ^ (-M) =
    ((t : ℂ) ^ (E - D - 1) * (k : ℂ) ^ (-D)) *
      ((z : ℂ) ^ (C - (D - M) - 1) *
        ((1 + k⁻¹ * z : ℝ) : ℂ) ^ (-(C - (D - M) + (2 * (D - M) - C))))
  rw [he, ofReal_inv_cpow (by positivity), neg_neg, hP,
    cpow_ofReal_mul (by positivity) (by positivity), cpow_ofReal_mul hz.le hk.le,
    cpow_ofReal_mul hz.le (by positivity),
    show C - (D - M) + (2 * (D - M) - C) = D - M by ring]
  have hZ : (z : ℂ) ^ (C - 1) * (z : ℂ) ^ (-D) * (z : ℂ) ^ M =
      (z : ℂ) ^ (C - (D - M) - 1) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hz.ne'), ← cpow_add _ _ (ofReal_ne_zero.mpr hz.ne')]
    congr 1
    ring
  have hQ : 0 < 1 + k⁻¹ * z := by positivity
  have hQ' : ((1 + k⁻¹ * z : ℝ) : ℂ) ^ (-D) * ((1 + k⁻¹ * z : ℝ) : ℂ) ^ M =
      ((1 + k⁻¹ * z : ℝ) : ℂ) ^ (-(D - M)) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hQ.ne')]
    congr 1
    ring
  rw [← hZ, ← hQ']
  ring

private theorem i16Base1_eq (E C D M : ℂ) {x : Fin 1 → ℝ} (hx : x ∈ posOrthant 1) :
    i16Base1 E D x * (i16Scale1 x : ℂ) ^ (-(C - (D - M))) =
      betaPrimeIntegrand (E - D) (2 * D + (D - M) - C - E) 1 (x 0) := by
  have h := i16K_pos (mem_posOrthant.mp hx 0)
  unfold i16Base1 i16Scale1 betaPrimeIntegrand
  rw [one_mul, ofReal_inv_cpow h, neg_neg, mul_assoc,
    ← cpow_add _ _ (ofReal_ne_zero.mpr h.ne')]
  congr 2
  ring

/-- The Beta factors for the LP integral in photon, shell and tadpole order. -/
@[expose]
noncomputable def d8I16BetaProduct (E C B A D : ℂ) : ℂ :=
  let M := A + B - D
  let S := D - M
  (Gamma (E - D) * Gamma (2 * D + S - C - E) / Gamma (D + S - C)) *
    (Gamma (C - S) * Gamma (2 * S - C) / Gamma S) *
    (Gamma M * Gamma (D - B) / Gamma A) *
    (Gamma A * Gamma (D - A) / Gamma D)

/-- The four-dimensional absolute integral and its evaluation. -/
theorem d8I16Integral (E C B A D : ℂ)
    (hA : 0 < A.re) (hDA : 0 < (D - A).re) (hDB : 0 < (D - B).re)
    (hM : 0 < (A + B - D).re)
    (hC : 0 < (C - (D - (A + B - D))).re)
    (hS : 0 < (2 * (D - (A + B - D)) - C).re)
    (hE : 0 < (E - D).re)
    (hT : 0 < (2 * D + (D - (A + B - D)) - C - E).re) :
    LPConvergent d8I16Poly ![E, C, B, A] (2 * D) ∧
      lpIntegral d8I16Poly ![E, C, B, A] (2 * D) = d8I16BetaProduct E C B A D := by
  let M := A + B - D
  let S := D - M
  let f (x : Fin 1 → ℝ) := i16Base1 E D x * (i16Scale1 x : ℂ) ^ (-(C - S))
  have hdom : (fun x : Fin 1 → ℝ => x 0) ⁻¹' Ioi (0 : ℝ) = posOrthant 1 := by
    ext x
    exact ⟨fun h => mem_posOrthant.mpr (fun i => by fin_cases i; exact h),
      fun h => mem_posOrthant.mp h 0⟩
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique ..
  have hm : MeasurePreserving e volume volume := volume_preserving_funUnique ..
  have hI₁ : IntegrableOn f (posOrthant 1) := by
    have H := (hm.integrableOn_comp_preimage e.measurableEmbedding).mpr
      (integrableOn_betaPrime hE hT one_pos)
    change IntegrableOn (fun x : Fin 1 → ℝ => betaPrimeIntegrand _ _ 1 (x 0))
      ((fun x : Fin 1 → ℝ => x 0) ⁻¹' Ioi 0) at H
    rw [hdom] at H
    exact H.congr_fun (fun _ hx => (i16Base1_eq E C D M hx).symm) (measurableSet_posOrthant 1)
  have he₁ : (∫ x in posOrthant 1, f x) =
      Gamma (E - D) * Gamma (2 * D + S - C - E) / Gamma (D + S - C) := by
    rw [setIntegral_congr_fun (measurableSet_posOrthant 1) (fun _ hx => i16Base1_eq E C D M hx)]
    have H := hm.setIntegral_preimage_emb e.measurableEmbedding
      (betaPrimeIntegrand (E - D) (2 * D + S - C - E) 1) (Ioi 0)
    change (∫ x in (fun x : Fin 1 → ℝ => x 0) ⁻¹' Ioi 0, betaPrimeIntegrand _ _ 1 (x 0)) = _ at H
    rw [hdom] at H
    rw [H, integral_betaPrime hE hT one_pos, Complex.ofReal_one, one_cpow, one_mul,
      show E - D + (2 * D + S - C - E) = D + S - C by ring]
  obtain ⟨hI₂, he₂⟩ := i16Fiber hC hS
    (f := fun x => i16Base2 E C D x * (i16Scale2 x : ℂ) ^ (-M))
    (by unfold i16Base2 i16Scale2 i16P i16K; fun_prop)
    (fun x hx => inv_pos.mpr (i16K_pos (mem_posOrthant.mp hx 0)))
    (fun _ hz _ hx => i16Base2_snoc E C D M hz hx)
    (c := i16Scale1) (fun _ _ => rfl) hI₁
  obtain ⟨hI₃, he₃⟩ := i16Fiber hM hDB
    (f := fun x => i16Base3 E C B D x * (i16Scale3 x : ℂ) ^ (-A))
    (by unfold i16Base3 i16Scale3 i16P i16K; fun_prop)
    (fun x hx => div_pos (i16K_pos (mem_posOrthant.mp hx 0))
      (i16P_pos (mem_posOrthant.mp hx 0) (mem_posOrthant.mp hx 1)))
    (fun _ hy _ hx => i16Base3_snoc E C B A D hy hx)
    (c := i16Scale2) (fun _ _ => rfl) hI₂
  obtain ⟨hI₄, he₄⟩ := i16Fiber hA hDA
    (f := lpIntegrand d8I16Poly ![E, C, B, A] (2 * D))
    (measurable_lpIntegrand (by unfold d8I16Poly; fun_prop) _ _)
    (fun x hx => by
      have ht := mem_posOrthant.mp hx 0
      have hy := mem_posOrthant.mp hx 2
      have hp := i16P_pos ht (mem_posOrthant.mp hx 1)
      have hk := i16K_pos ht
      unfold i16Scale3
      positivity)
    (fun _ hu _ hx => i16LP_snoc E C B A D hu hx) (fun _ _ => rfl) hI₃
  refine ⟨hI₄, ?_⟩
  unfold lpIntegral d8I16BetaProduct
  rw [he₄, he₃]
  change ((∫ x in posOrthant 2, i16Base2 E C D x * ↑(i16Scale2 x) ^ (-M)) * _) * _ = _
  rw [he₂]
  change (((∫ x in posOrthant 1, f x) * _) * _) * _ = _
  rw [he₁,
    show C - S + (2 * S - C) = S by ring,
    show M + (D - B) = A by dsimp [M]; ring,
    show A + (D - A) = D by ring]

end QED.ThreeLoopD
