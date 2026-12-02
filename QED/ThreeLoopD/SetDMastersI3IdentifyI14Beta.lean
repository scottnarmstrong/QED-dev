/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3IdentifyI14Poly
import QED.DimReg.ThreeLoopVal8PairBeta
import QED.DimReg.BetaPrimeNested
import QED.DimReg.OneLoopQuadratic

/-!
# Beta integrals on the I₁₄ face

The two massless parameters enter the determinant bilinearly. Integrating
them successively gives two Beta factors and leaves the radial quadrant
integral of `QED/DimReg/ThreeLoopVal8PairBeta.lean`.
-/

public section

open Complex MeasureTheory Set QED.DimReg QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD

private theorem i14PowersDiv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a : ℂ) :
    ((x / y : ℝ) : ℂ) ^ a = (x : ℂ) ^ a * (y : ℂ) ^ (-a) := by
  rw [div_eq_mul_inv, ofReal_mul_inv_cpow hx.le hy]

private noncomputable def i14Weight (C E : ℂ) (r s : ℝ) : ℂ :=
  (r : ℂ) ^ (C - 1) * (s : ℂ) ^ (E - 1)

private noncomputable def i14Stage1 (C E A D : ℂ) (x : Fin 3 → ℝ) : ℂ :=
  i14Weight C E (x 0) (x 1) * (x 2 : ℂ) ^ (A - 1) *
    ((((1 + x 0 + x 1) * (x 0 * x 1) * x 2 : ℝ)) : ℂ) ^ (-D)

private noncomputable def i14Scale1 (x : Fin 3 → ℝ) : ℝ :=
  (x 0 * x 1 + (x 0 + x 1) * x 2) / (x 0 * x 1 * x 2)

private noncomputable def i14Stage2 (C E D : ℂ) (x : Fin 2 → ℝ) : ℂ :=
  i14Weight C E (x 0) (x 1) * ((1 + x 0 + x 1 : ℝ) : ℂ) ^ (-D) *
    ((x 0 * x 1 : ℝ) : ℂ) ^ (-D)

private noncomputable def i14Scale2 (x : Fin 2 → ℝ) : ℝ := (x 0 + x 1) / (x 0 * x 1)

private theorem i14Scale1_pos (x : Fin 3 → ℝ) (hx : x ∈ posOrthant 3) :
    0 < i14Scale1 x := by
  have H := mem_posOrthant.mp hx
  have h0 := H 0
  have h1 := H 1
  have h2 := H 2
  unfold i14Scale1
  positivity

private theorem i14Scale2_pos (x : Fin 2 → ℝ) (hx : x ∈ posOrthant 2) :
    0 < i14Scale2 x := by
  have H := mem_posOrthant.mp hx
  have h0 := H 0
  have h1 := H 1
  unfold i14Scale2
  positivity

private theorem i14LP_snoc (C E A B d : ℂ) {u : ℝ} (hu : 0 < u)
    {x : Fin 3 → ℝ} (hx : x ∈ posOrthant 3) :
    lpIntegrand i14ActivePoly ![C,E,A,B] d (Fin.snoc x u) =
      i14Stage1 C E A (d / 2) x * betaPrimeIntegrand B (d / 2 - B) (i14Scale1 x) u := by
  let R := x 0 * x 1
  let M := x 0 + x 1
  let K := 1 + x 0 + x 1
  let t := x 2
  have hp := mem_posOrthant.mp hx
  have h0 := hp 0
  have h1 := hp 1
  have ht := hp 2
  have hRT : 0 < R * t := mul_pos (mul_pos h0 h1) ht
  have hK : 0 < K := by dsimp [K]; positivity
  have hKRT : 0 < K * R * t := by rw [mul_assoc]; exact mul_pos hK hRT
  have hc := i14Scale1_pos x hx
  have hpoly : i14ActivePoly (Fin.snoc x u) = K * R * t * (1 + i14Scale1 x * u) := by
    have H (i : Fin 3) : (Fin.snoc (α := fun _ : Fin 4 => ℝ) x u) i.castSucc = x i :=
      Fin.snoc_castSucc (α := fun _ : Fin 4 => ℝ) u x i
    have H' : (Fin.snoc (α := fun _ : Fin 4 => ℝ) x u) 3 = u :=
      Fin.snoc_last (α := fun _ : Fin 4 => ℝ) u x
    unfold i14ActivePoly
    rw [show (Fin.snoc x u : Fin 4 → ℝ) 0 = x 0 from H 0,
      show (Fin.snoc x u : Fin 4 → ℝ) 1 = x 1 from H 1,
      show (Fin.snoc x u : Fin 4 → ℝ) 2 = x 2 from H 2, H']
    change K * (R * (t + u) + M * t * u) = _
    have hs : i14Scale1 x = (R + M * t) / (R * t) := rfl
    rw [hs]
    have hR : R ≠ 0 := (mul_pos h0 h1).ne'
    have htn : t ≠ 0 := ht.ne'
    field_simp [hR, htn]
    ring
  unfold lpIntegrand
  rw [hpoly, cpow_ofReal_mul hKRT.le (by positivity)]
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  norm_num [Fin.prod_univ_three, i14Weight, i14Stage1, betaPrimeIntegrand, K, R, t]
  ring

private theorem i14Stage1_snoc (C E A B D : ℂ) {t : ℝ} (ht : 0 < t)
    {x : Fin 2 → ℝ} (hx : x ∈ posOrthant 2) :
    i14Stage1 C E A D (Fin.snoc x t) *
        (i14Scale1 (Fin.snoc x t) : ℂ) ^ (-B) =
      i14Stage2 C E D x *
        betaPrimeIntegrand (A + B - D) (D - A) (i14Scale2 x) t := by
  let R := x 0 * x 1
  let M := x 0 + x 1
  let K := 1 + x 0 + x 1
  have hp := mem_posOrthant.mp hx
  have h0 := hp 0
  have h1 := hp 1
  have hR : 0 < R := mul_pos h0 h1
  have hM : 0 < M := add_pos h0 h1
  have hK : 0 < K := by dsimp [K]; positivity
  have hsum : 0 < R + M * t := by positivity
  have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have H (i : Fin 2) : (Fin.snoc (α := fun _ : Fin 3 => ℝ) x t) i.castSucc = x i :=
    Fin.snoc_castSucc (α := fun _ : Fin 3 => ℝ) t x i
  have H' : (Fin.snoc (α := fun _ : Fin 3 => ℝ) x t) 2 = t :=
    Fin.snoc_last (α := fun _ : Fin 3 => ℝ) t x
  unfold i14Stage1 i14Stage2 i14Scale1 i14Scale2 betaPrimeIntegrand
  rw [show (Fin.snoc x t : Fin 3 → ℝ) 0 = x 0 from H 0,
    show (Fin.snoc x t : Fin 3 → ℝ) 1 = x 1 from H 1, H']
  change _ * (t : ℂ) ^ (A - 1) * ((K * R * t : ℝ) : ℂ) ^ (-D) *
      (((R + M * t) / (R * t) : ℝ) : ℂ) ^ (-B) =
      _ * (K : ℂ) ^ (-D) * (R : ℂ) ^ (-D) *
        ((t : ℂ) ^ (A + B - D - 1) *
          ((1 + M / R * t : ℝ) : ℂ) ^ (-(A + B - D + (D - A))))
  have he : R + M * t = R * (1 + M / R * t) := by field_simp [hR.ne']
  rw [i14PowersDiv hsum (mul_pos hR ht), neg_neg,
    cpow_ofReal_mul (mul_pos hK hR).le ht.le,
    cpow_ofReal_mul hK.le hR.le, cpow_ofReal_mul hR.le ht.le,
    he, cpow_ofReal_mul hR.le (by positivity),
    show A + B - D + (D - A) = B by ring]
  have htP : (t : ℂ) ^ (A - 1) * (t : ℂ) ^ (-D) * (t : ℂ) ^ B =
      (t : ℂ) ^ (A + B - D - 1) := by
    rw [← cpow_add _ _ ht0, ← cpow_add _ _ ht0]
    congr 1
    ring
  have hRP : (R : ℂ) ^ (-D) * (R : ℂ) ^ (-B) * (R : ℂ) ^ B =
      (R : ℂ) ^ (-D) := by
    rw [← cpow_add _ _ hR0, ← cpow_add _ _ hR0, neg_add_cancel_right]
  rw [← htP]
  nth_rw 2 [← hRP]
  ring

private theorem i14Stage2_eq (C E A B D : ℂ) {x : Fin 2 → ℝ}
    (hx : x ∈ posOrthant 2) :
    i14Stage2 C E D x * (i14Scale2 x : ℂ) ^ (-(A + B - D)) =
      pairBetaWeight (C + (A + B - D) - D) (E + (A + B - D) - D)
        (A + B - D) D (x 0, x 1) := by
  have hp := mem_posOrthant.mp hx
  have h0 := hp 0
  have h1 := hp 1
  have h00 : (x 0 : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
  have h10 : (x 1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1.ne'
  unfold i14Stage2 i14Scale2 i14Weight pairBetaWeight
  dsimp only [Prod.fst, Prod.snd]
  rw [i14PowersDiv (add_pos h0 h1) (mul_pos h0 h1), neg_neg,
    cpow_ofReal_mul h0.le h1.le, cpow_ofReal_mul h0.le h1.le]
  have he (r : ℂ) (hr : r ≠ 0) (u : ℂ) :
      r ^ (u - 1) * r ^ (-D) * r ^ (A + B - D) =
        r ^ (u + (A + B - D) - D - 1) := by
    rw [← cpow_add _ _ hr, ← cpow_add _ _ hr]
    congr 1
    ring
  rw [← he _ h00 C, ← he _ h10 E]
  ring

/-- The reduced LP integral for the two-mass vacuum with a bubble. -/
theorem i14Active_lp (C E A B d : ℂ)
    (hB : 0 < B.re) (hDB : 0 < (d / 2 - B).re) (hDA : 0 < (d / 2 - A).re)
    (hN : 0 < (A + B - d / 2).re)
    (hX : 0 < (C + (A + B - d / 2) - d / 2).re)
    (hY : 0 < (E + (A + B - d / 2) - d / 2).re)
    (hZ : 0 < ((C + (A + B - d / 2) - d / 2) +
      (E + (A + B - d / 2) - d / 2) - (A + B - d / 2)).re)
    (hDZ : 0 < (d / 2 - ((C + (A + B - d / 2) - d / 2) +
      (E + (A + B - d / 2) - d / 2) - (A + B - d / 2))).re) :
    let D := d / 2
    let N := A + B - D
    let X := C + N - D
    let Y := E + N - D
    let Z := X + Y - N
    LPConvergent i14ActivePoly ![C,E,A,B] d ∧
      lpIntegral i14ActivePoly ![C,E,A,B] d =
        ((Gamma Z * Gamma (D - Z) / Gamma D) * (Gamma X * Gamma Y / Gamma (X + Y))) *
          (Gamma N * Gamma (D - A) / Gamma (N + (D - A))) *
          (Gamma B * Gamma (D - B) / Gamma (B + (D - B))) := by
  dsimp only
  let D := d / 2
  let N := A + B - D
  let X := C + N - D
  let Y := E + N - D
  let Z := X + Y - N
  let f₂ (x : Fin 2 → ℝ) :=
    i14Stage2 C E D x * (i14Scale2 x : ℂ) ^ (-N)
  let f₃ (x : Fin 3 → ℝ) :=
    i14Stage1 C E A D x * (i14Scale1 x : ℂ) ^ (-B)
  let f₄ := lpIntegrand i14ActivePoly ![C,E,A,B] d
  obtain ⟨hbI, hbE⟩ := integral_pairBetaWeight hX hY hZ hDZ
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hm := volume_preserving_finTwoArrow ℝ
  have hI₂ : IntegrableOn f₂ (posOrthant 2) := by
    have H := (hm.integrableOn_comp_preimage e.measurableEmbedding).mpr hbI
    rw [preimage_finTwoArrow_Ioi_prod] at H
    exact H.congr_fun (fun x hx => (i14Stage2_eq C E A B D hx).symm)
      (measurableSet_posOrthant 2)
  have he₂ : (∫ x in posOrthant 2, f₂ x) =
      (Gamma Z * Gamma (D - Z) / Gamma D) * (Gamma X * Gamma Y / Gamma (X + Y)) := by
    have H := hm.setIntegral_preimage_emb e.measurableEmbedding
      (pairBetaWeight X Y N D) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
    rw [preimage_finTwoArrow_Ioi_prod] at H
    rw [← hbE, ← H]
    exact setIntegral_congr_fun (measurableSet_posOrthant 2) fun x hx =>
      i14Stage2_eq C E A B D hx
  have hm₃' : Measurable f₃ := by
    unfold f₃ i14Stage1 i14Scale1 i14Weight
    fun_prop
  have hm₃ := hm₃'.comp (measurable_snoc_swap 2)
  have hi₃ := integrableOn_prod_betaPrime (measurableSet_posOrthant 2) hN hDA
    hm₃.aestronglyMeasurable i14Scale2_pos (fun t ht x hx => i14Stage1_snoc C E A B D ht hx) hI₂
  have hI₃ : IntegrableOn f₃ (posOrthant 3) := integrableOn_posOrthant_snoc.mpr hi₃
  have he₃ : (∫ x in posOrthant 3, f₃ x) =
      ((Gamma Z * Gamma (D - Z) / Gamma D) * (Gamma X * Gamma Y / Gamma (X + Y))) *
        (Gamma N * Gamma (D - A) / Gamma (N + (D - A))) := by
    rw [setIntegral_posOrthant_snoc, ← he₂]
    exact integral_prod_betaPrime (measurableSet_posOrthant 2) hN hDA
      hm₃.aestronglyMeasurable i14Scale2_pos (fun t ht x hx => i14Stage1_snoc C E A B D ht hx) hI₂
  have hm₄ := (measurable_lpIntegrand (G := i14ActivePoly)
    (by unfold i14ActivePoly; fun_prop) ![C,E,A,B] d).comp (measurable_snoc_swap 3)
  have hi₄ := integrableOn_prod_betaPrime (measurableSet_posOrthant 3) hB hDB
    hm₄.aestronglyMeasurable i14Scale1_pos (fun t ht x hx => i14LP_snoc C E A B d ht hx) hI₃
  refine ⟨integrableOn_posOrthant_snoc.mpr hi₄, ?_⟩
  rw [lpIntegral, setIntegral_posOrthant_snoc]
  change (∫ z in Ioi 0 ×ˢ posOrthant 3, f₄ (Fin.snoc z.2 z.1)
    ∂((volume : Measure ℝ).prod volume)) = _
  rw [← he₃]
  exact integral_prod_betaPrime (measurableSet_posOrthant 3) hB hDB
    hm₄.aestronglyMeasurable i14Scale1_pos (fun t ht x hx => i14LP_snoc C E A B d ht hx) hI₃

end QED.ThreeLoopD
