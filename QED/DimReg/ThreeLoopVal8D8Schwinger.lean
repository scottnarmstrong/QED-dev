/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.TwoLoopBridgeSchwingerProj
import QED.DimReg.ThreeLoopFaceConv

/-!
# Absolutely convergent Schwinger representations

The two ray integrations in
`QED/DimReg/TwoLoopBridgeLP.lean` and
`QED/DimReg/TwoLoopBridgeSchwingerProj.lean` give the same normalized
result. An independent positive line can then be integrated separately.
-/

public section

open MeasureTheory Set Complex MvPolynomial QED.DimReg.ThreeLoop

namespace QED.DimReg

/-- Under the two radial convergence inequalities the normalized Lee–Pomeransky value is
the Gamma-normalized Schwinger integral. -/
theorem d8_integral_eq_schwinger {m : ℕ} (P : FeynmanFamily (m + 1))
    (ν : Fin (m + 1) → ℂ) (d : ℂ) (hP : P.IsHomogeneous)
    (hU : ∀ x : Fin (m + 1) → ℝ, (∀ i, 0 < x i) → 0 < eval x P.U)
    (hF : ∀ x : Fin (m + 1) → ℝ, (∀ i, 0 < x i) → 0 < eval x P.F)
    (ha : 0 < (P.projA ν d).re) (hb : 0 < (P.projB ν d).re)
    (hLP : LPConvergent P.lpPoly ν d) :
    IntegrableOn (P.schwIntegrand ν d) (posOrthant (m + 1)) ∧
      P.integral ν d =
        (∫ x in posOrthant (m + 1), P.schwIntegrand ν d x) / (∏ i, Gamma (ν i)) := by
  have hp := (LPChange.lpConvergent_iff_proj P ν d hP hU hF ha hb).mp hLP
  have hs := (SchwingerProj.integrableOn_schwIntegrand_iff P ν d hP hU hF ha).mpr hp
  refine ⟨hs, ?_⟩
  rw [SchwingerProj.integral_schwIntegrand_eq_proj P ν d hP hU hF ha hs,
    LPChange.integral_eq_proj P ν d hP hU hF ha hb hLP]
  ring

/-- Factor off the last coordinate of an orthant integral. -/
theorem d8_integral_posOrthant_snoc_factor {N : ℕ} {f : (Fin (N + 1) → ℝ) → ℂ}
    {g : ℝ → ℂ} {h : (Fin N → ℝ) → ℂ}
    (he : ∀ t > 0, ∀ x ∈ posOrthant N, f (Fin.snoc x t) = g t * h x) :
    (∫ x in posOrthant (N + 1), f x) =
      (∫ t in Ioi (0 : ℝ), g t) * (∫ x in posOrthant N, h x) := by
  rw [setIntegral_posOrthant_snoc]
  refine (setIntegral_congr_fun (measurableSet_Ioi.prod (measurableSet_posOrthant N))
      (fun z hz => he z.1 hz.1 z.2 hz.2)).trans ?_
  exact setIntegral_prod_mul g h _ _

/-- A nonzero factor on the last coordinate preserves integrability of the remaining density. -/
theorem d8_integrableOn_of_snoc_factor {N : ℕ} {f : (Fin (N + 1) → ℝ) → ℂ}
    {g : ℝ → ℂ} {h : (Fin N → ℝ) → ℂ}
    (he : ∀ t > 0, ∀ x ∈ posOrthant N, f (Fin.snoc x t) = g t * h x)
    (hg : ∀ t > 0, g t ≠ 0) (hf : IntegrableOn f (posOrthant (N + 1))) :
    IntegrableOn h (posOrthant N) := by
  have hI := integrableOn_posOrthant_snoc.mp hf
  unfold IntegrableOn at hI
  rw [← Measure.prod_restrict] at hI
  have hI' := hI.prod_right_ae
  have hpos := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi 0) measurableSet_Ioi
  have hBoth : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      0 < t ∧ IntegrableOn (fun x => f (Fin.snoc x t)) (posOrthant N) :=
    hpos.and hI'
  have : NeZero ((volume : Measure ℝ).restrict (Ioi 0)) := by
    refine ⟨fun h0 => ?_⟩
    have H := congrArg (fun μ : Measure ℝ => μ (Ioo 0 1)) h0
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr Ioo_subset_Ioi_self,
      Real.volume_Ioo] at H
    norm_num at H
  obtain ⟨t, ht, hInt⟩ := hBoth.exists
  have H := hInt.congr_fun (fun x hx => he t ht x hx) (measurableSet_posOrthant N)
  have HI : IntegrableOn (fun x => (g t)⁻¹ * (g t * h x)) (posOrthant N) :=
    H.const_mul (g t)⁻¹
  refine HI.congr_fun (fun x _ => ?_) (measurableSet_posOrthant N)
  change (g t)⁻¹ * (g t * h x) = h x
  rw [← mul_assoc, inv_mul_cancel₀ (hg t ht), one_mul]

end QED.DimReg
