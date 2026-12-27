/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ValueGraphs
public import QED.FourLoop.SetOneD.ShiftMass

/-!
# The polarization with a single closed loop, before the photon counterterm

`tensorDensityAt b` is `tensorDensity` for external photons polarized in the direction `b`. At
spacelike momentum the graphs with a single closed loop and their mass counterterms are the integral
of this density over the parameters of the two inner photons (`total_value`). `regulatedPol_total`
is the resulting formula for `regulatedPol`; it still contains the photon counterterm.
-/

@[expose] public section
open QED.WickModel
namespace QED.FourLoop.QuenchedLoop.Euclid
noncomputable section
open Complex MeasureTheory Set
open QED.Graded QED.OrderNine QED.Numerical.Level
open QED.FourLoop.QuenchedLoop.Rows QED.FourLoop.Nested
open QED.ChainProof.SetANestedAt (spVec)
open QED.ChainPilot.KS (Physical)

variable (b : Fin 4) {X : Params} {κ : ℝ}

/-- `tensorDensity` for external photons polarized in the direction `b`. -/
def tensorDensityAt (X : Params) (t : ℝ × ℝ) (κ : ℝ) : ℝ :=
  loopTensorAt b X 2 0 ![t.1, t.2] κ +
    (QuenchedLoop.massOne t.1 * loopTensorAt b X 1 1 ![t.2] κ +
      QuenchedLoop.massOne t.2 * loopTensorAt b X 1 1 ![t.1] κ) / 2 +
    (QuenchedLoop.massTwo t.1 t.2 + QuenchedLoop.massTwo t.2 t.1) / 2 *
      loopTensorAt b X 0 1 ![] κ +
    QuenchedLoop.massOne t.1 * QuenchedLoop.massOne t.2 * loopTensorAt b X 0 2 ![] κ

theorem tensorDensityAt_two (X : Params) (t : ℝ × ℝ) (κ : ℝ) :
    tensorDensityAt 2 X t κ = tensorDensity X t κ := by
  simp only [tensorDensityAt, tensorDensity, loopTensorAt_two]

theorem quadrant_prod : (volume.restrict quadrant : Measure (ℝ × ℝ)) =
    (volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) := by
  rw [Measure.prod_restrict]
  rfl

/-- Exchange of the two parameters. -/
theorem quadrant_swap {f : ℝ × ℝ → ℝ} (h : IntegrableOn f quadrant) :
    IntegrableOn (fun t => f t.swap) quadrant ∧
      ∫ t in quadrant, f t.swap = ∫ t in quadrant, f t := by
  rw [IntegrableOn, quadrant_prod] at h ⊢
  exact ⟨h.swap, integral_prod_swap _⟩

/-- The density integrated term by term. -/
theorem density_integral (hX : Physical X) (hκ : 0 < κ) :
    IntegrableOn (fun t => pairWeight X t * tensorDensityAt b X t κ) quadrant ∧
      ∫ t in quadrant, pairWeight X t * tensorDensityAt b X t κ =
        (∫ t in quadrant, pairWeight X t * loopTensorAt b X 2 0 ![t.1,t.2] κ) +
        (∫ a in Ioi 0, photonWeight X a * QuenchedLoop.massOne a) *
          (∫ a in Ioi 0, photonWeight X a * loopTensorAt b X 1 1 ![a] κ) +
        (∫ t in quadrant, photonWeight X t.1 * photonWeight X t.2 *
          QuenchedLoop.massTwo t.1 t.2) * loopTensorAt b X 0 1 ![] κ +
        (∫ a in Ioi 0, photonWeight X a * QuenchedLoop.massOne a) ^ 2 *
          loopTensorAt b X 0 2 ![] κ := by
  have h1 := (bare_value b hX hκ).1
  have h2 := (two_value b hX hκ).1
  have hm := massOne_integrable hX
  have h3 := (shiftOne_photon hX (someLower_spec hX.toRegulated)).1
  have j2 : IntegrableOn (fun t : ℝ × ℝ => (photonWeight X t.1 * QuenchedLoop.massOne t.1) *
      (photonWeight X t.2 * loopTensorAt b X 1 1 ![t.2] κ)) quadrant := by
    rw [IntegrableOn, quadrant_prod]
    exact hm.mul_prod h2
  have j4 : IntegrableOn (fun t : ℝ × ℝ => (photonWeight X t.1 * QuenchedLoop.massOne t.1) *
      (photonWeight X t.2 * QuenchedLoop.massOne t.2)) quadrant := by
    rw [IntegrableOn, quadrant_prod]
    exact hm.mul_prod hm
  have v2 : ∫ t in quadrant, (photonWeight X t.1 * QuenchedLoop.massOne t.1) *
      (photonWeight X t.2 * loopTensorAt b X 1 1 ![t.2] κ) =
        (∫ a in Ioi 0, photonWeight X a * QuenchedLoop.massOne a) *
          ∫ a in Ioi 0, photonWeight X a * loopTensorAt b X 1 1 ![a] κ := by
    rw [quadrant_prod]
    exact integral_prod_mul (fun a => photonWeight X a * QuenchedLoop.massOne a)
      (fun a => photonWeight X a * loopTensorAt b X 1 1 ![a] κ)
  have v4 : ∫ t in quadrant, (photonWeight X t.1 * QuenchedLoop.massOne t.1) *
      (photonWeight X t.2 * QuenchedLoop.massOne t.2) =
        (∫ a in Ioi 0, photonWeight X a * QuenchedLoop.massOne a) ^ 2 := by
    rw [quadrant_prod, sq]
    exact integral_prod_mul (fun a => photonWeight X a * QuenchedLoop.massOne a)
      (fun a => photonWeight X a * QuenchedLoop.massOne a)
  obtain ⟨s2, w2⟩ := quadrant_swap j2
  obtain ⟨s3, w3⟩ := quadrant_swap h3
  have e : (fun t => pairWeight X t * tensorDensityAt b X t κ) = fun t : ℝ × ℝ =>
      ((pairWeight X t * loopTensorAt b X 2 0 ![t.1,t.2] κ +
        1 / 2 * ((photonWeight X t.1 * QuenchedLoop.massOne t.1) *
          (photonWeight X t.2 * loopTensorAt b X 1 1 ![t.2] κ) +
          (photonWeight X t.swap.1 * QuenchedLoop.massOne t.swap.1) *
            (photonWeight X t.swap.2 * loopTensorAt b X 1 1 ![t.swap.2] κ))) +
        (loopTensorAt b X 0 1 ![] κ / 2) * (photonWeight X t.1 * photonWeight X t.2 *
          QuenchedLoop.massTwo t.1 t.2 + photonWeight X t.swap.1 * photonWeight X t.swap.2 *
            QuenchedLoop.massTwo t.swap.1 t.swap.2)) +
        loopTensorAt b X 0 2 ![] κ * ((photonWeight X t.1 * QuenchedLoop.massOne t.1) *
          (photonWeight X t.2 * QuenchedLoop.massOne t.2)) := by
    funext t
    simp only [tensorDensityAt, pairWeight, Prod.fst_swap, Prod.snd_swap]
    ring
  have i2 := (j2.add s2).const_mul (1 / 2)
  have i3 := (h3.add s3).const_mul (loopTensorAt b X 0 1 ![] κ / 2)
  have i4 := j4.const_mul (loopTensorAt b X 0 2 ![] κ)
  rw [e]
  refine ⟨((h1.add i2).add i3).add i4, ?_⟩
  refine (integral_add ((h1.add i2).add i3) i4).trans ?_
  have a1 := integral_add (h1.add i2) i3
  have a2 := integral_add h1 i2
  have a3 := integral_add j2 s2
  have a4 := integral_add h3 s3
  simp only [Pi.add_apply] at a1 a2 a3 a4 ⊢
  rw [a1, a2, integral_const_mul, integral_const_mul, integral_const_mul, a3, a4, w2, w3, v2, v4]
  ring

/-- **The graphs with a single closed loop and their mass counterterms**, at spacelike momentum,
are the integral of `tensorDensityAt` over the parameters of the two inner photons. -/
theorem total_value (hX : Physical X) {D : Ct} (hD : lower X D) (hκ : 0 < κ) :
    IntegrableOn (fun t => pairWeight X t * tensorDensityAt b X t κ) quadrant ∧
      (I * loopSum X D (spVec (X.m ^ 2 * κ ^ 2)) b b).re = X.m ^ 2 * coupling X ^ 3 *
        ∫ t in quadrant, pairWeight X t * tensorDensityAt b X t κ := by
  obtain ⟨hi, hv⟩ := density_integral b hX hκ
  refine ⟨hi, ?_⟩
  have h1 := (bare_value b hX hκ).2
  have h2 := (two_value b hX hκ).2
  have h3 := one_value b hX.toRegulated hκ
  have h4 := twice_value b hX.toRegulated hκ
  have s0 := shiftZero_photon hX hD
  have s1 := (shiftOne_photon hX hD).2
  have hu : X.e ^ 2 / (4 * Real.pi ^ 2) = coupling X := rfl
  rw [hu] at s0 s1
  have e : I * loopSum X D (spVec (X.m ^ 2 * κ ^ 2)) b b =
      I * bareSum X (spVec (X.m ^ 2 * κ ^ 2)) b b +
      ((shiftZero D : ℝ) : ℂ) * (I * Rows.massTwo X (spVec (X.m ^ 2 * κ ^ 2)) b b) +
      ((X.e ^ 2 * (shiftOne X D - D.d₂ electron 0 * shiftZero D) : ℝ) : ℂ) *
        (I * Rows.massOne X (spVec (X.m ^ 2 * κ ^ 2)) b b) +
      ((shiftZero D ^ 2 : ℝ) : ℂ) * (I * massTwice X (spVec (X.m ^ 2 * κ ^ 2)) b b) := by
    rw [loopSum]
    push_cast
    ring
  rw [e, add_re, add_re, add_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul, h1, h2, h3, h4, hv]
  set J := ∫ a in Ioi 0, photonWeight X a * QuenchedLoop.massOne a
  set L := ∫ a in Ioi 0, photonWeight X a * loopTensorAt b X 1 1 ![a] κ
  linear_combination X.m ^ 2 * coupling X ^ 2 * L * s0 +
    X.m ^ 2 * coupling X * loopTensorAt b X 0 1 ![] κ * s1 +
    X.m ^ 2 * coupling X * loopTensorAt b X 0 2 ![] κ *
      (X.e ^ 2 * shiftZero D + coupling X * J) * s0

/-- **The regulated polarization before the subtraction**: the integral of `tensorDensity` minus
the photon counterterm. -/
theorem regulatedPol_total (hX : Physical X) {s : ℝ} (hs : 0 < s) :
    regulatedPol X s = (∫ t in quadrant, pairWeight X t * tensorDensity X t √s) / s -
      (((X.e ^ 6 * (quenchedShare X (someLower X)).2 : ℝ) : ℂ) *
        GradedProof.VP2.vpT (spVec (X.m ^ 2 * s)) 2 2).re /
          (X.e ^ 6 / (64 * Real.pi ^ 6) * (X.m ^ 2 * s)) := by
  have hm := hX.toRegulated.hm
  have he := hX.toRegulated.he
  have h := regulatedPol_eq_loopSum hX (K := X.m ^ 2 * s)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hm.ne')] at h
  have v := (total_value 2 hX (someLower_spec hX.toRegulated) (Real.sqrt_pos.mpr hs)).2
  rw [Real.sq_sqrt hs.le] at v
  simp only [tensorDensityAt_two] at v
  rw [h, sub_re, v, sub_div, coupling]
  congr 1
  have := Real.pi_ne_zero
  field_simp
  ring

end
end QED.FourLoop.QuenchedLoop.Euclid
end
