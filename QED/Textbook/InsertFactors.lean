/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertStatement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Differentiating the fermion factors at zero transfer
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel QED.Graded QED.PowerCounting
open QED.PowerCounting.Frame QED.Dirac QED.TwoLoop.Bridge QED.ChainProof.RepsIntBB
open QED.ChainProof.SetALinkV Matrix
open scoped Classical Matrix.Norms.Operator

namespace QED.Textbook.Insertion

noncomputable section

variable {F : Type}

private theorem slash_complex_smul (r : ℂ) (v : CVec) :
    slashC (r • v) = r • slashC v := by
  simp only [slashC, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem slash_real_smul (r : ℝ) (v : CVec) :
    slashC (r • v) = r • slashC v := by
  change slashC ((r : ℂ) • v) = (r : ℂ) • slashC v
  exact slash_complex_smul _ _

/-- Slashing the covariant coordinate direction gives the corresponding Dirac matrix. -/
theorem slash_direction (ν : Fin 4) : slashC (cv (direction ν)) = gamma ν := by
  have h : direction ν = fun i => Minkowski.metric i ν := by
    funext i
    by_cases hi : i = ν
    · subst i
      simp [direction]
    · simp [direction, hi, Minkowski.metric]
  rw [h, slashC_cv]
  simp [slash, Minkowski.lower, Minkowski.metric_mul_metric, apply_ite Complex.ofReal]

/-- The propagator is the inverse of i times the sum of the mass and the slashed momentum,
away from its mass pole. -/
theorem electron_left_inverse (Φ : Lepton.Flavors F) (f : F) (w : CVec)
    (hw : denC (Φ.mass f) 0 w ≠ 0) :
    (I • Polarization.companion (Φ.mass f) w) * electron Φ f w = 1 := by
  simp only [electron, QED.LeptonFamilies.prop, epC, Matrix.smul_mul, Matrix.mul_smul,
    Polarization.companion_prod, smul_smul]
  rw [mul_mul_mul_comm, one_div, inv_mul_cancel₀ I_ne_zero, one_mul,
    inv_mul_cancel₀ hw, one_smul]

/-- The same inverse holds for the reversed product of spin matrices. -/
theorem electron_right_inverse (Φ : Lepton.Flavors F) (f : F) (w : CVec)
    (hw : denC (Φ.mass f) 0 w ≠ 0) :
    electron Φ f w * (I • Polarization.companion (Φ.mass f) w) = 1 :=
  mul_eq_one_comm.mp (electron_left_inverse Φ f w hw)

private theorem den_continuous (m : ℝ) : Continuous (fun k : CVec => denC m 0 k) :=
  (differentiable_dotC.continuous.add continuous_const).sub continuous_const

private theorem electron_continuousAt (Φ : Lepton.Flavors F) (f : F) (w : CVec)
    (hw : denC (Φ.mass f) 0 w ≠ 0) : ContinuousAt (electron Φ f) w := by
  have hs : Continuous slashC := (show Differentiable ℂ slashC from
    fun _ => differentiableAt_slashC differentiableAt_id).continuous
  unfold electron QED.LeptonFamilies.prop
  exact (show ContinuousAt (fun _ : CVec => (1 / I : ℂ)) w from continuousAt_const).smul
    (((den_continuous _).continuousAt.inv₀ hw).smul
      (continuousAt_const.sub hs.continuousAt))

/-- The exact difference of two propagators is their product with minus the change
of the inverse propagator between them. -/
theorem electron_increment (Φ : Lepton.Flavors F) (f : F) (w v : CVec) (s : ℝ)
    (hw : denC (Φ.mass f) 0 w ≠ 0)
    (hv : denC (Φ.mass f) 0 (w + s • v) ≠ 0) :
    electron Φ f (w + s • v) - electron Φ f w =
      s • (-(electron Φ f (w + s • v) * (I • slashC v) * electron Φ f w)) := by
  have hi :
      I • Polarization.companion (Φ.mass f) w -
        I • Polarization.companion (Φ.mass f) (w + s • v) = -(s • (I • slashC v)) := by
    simp only [Polarization.companion, Polarization.slash_add_complex, slash_real_smul,
      smul_add, smul_comm I s]
    abel
  calc
    _ = electron Φ f (w + s • v) *
        (I • Polarization.companion (Φ.mass f) w -
          I • Polarization.companion (Φ.mass f) (w + s • v)) * electron Φ f w := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, electron_left_inverse Φ f w hw,
        Matrix.mul_one, electron_right_inverse Φ f _ hv, Matrix.one_mul]
    _ = _ := by
      rw [hi]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, smul_neg]

/-- The derivative of the fermion propagator inserts minus i times the slashed
direction between two copies of that propagator. -/
theorem electron_derivative (Φ : Lepton.Flavors F) (f : F) (w v : CVec)
    (hw : denC (Φ.mass f) 0 w ≠ 0) :
    HasDerivAt (fun s : ℝ => electron Φ f (w + s • v))
      (-(electron Φ f w * (I • slashC v) * electron Φ f w)) 0 := by
  have hpath : Continuous (fun s : ℝ => w + s • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : w + (0 : ℝ) • v = w := by simp
  have hc : ContinuousAt (fun s : ℝ => electron Φ f (w + s • v)) 0 := by
    exact (electron_continuousAt Φ f w hw).comp_of_eq hpath.continuousAt h0
  have hn : ∀ᶠ s : ℝ in 𝓝 0, denC (Φ.mass f) 0 (w + s • v) ≠ 0 := by
    have hh := ((den_continuous (Φ.mass f)).comp hpath).continuousAt (x := 0)
    exact hh.eventually_ne (by simpa only [Function.comp_apply, h0] using hw)
  apply (hasDerivAt_iff_tendsto_slope_zero (𝕜 := ℝ) (F := Mat)).mpr
  let H := fun s : ℝ => -(electron Φ f (w + s • v) * (I • slashC v) * electron Φ f w)
  have hH : ContinuousAt H 0 := ((hc.mul continuousAt_const).mul continuousAt_const).neg
  have hH0 : H 0 = -(electron Φ f w * (I • slashC v) * electron Φ f w) := by
    simp [H]
  rw [← hH0]
  refine (hH.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with s hs hns
  have hne : s ≠ 0 := hs
  rw [zero_add, h0, electron_increment Φ f w v s hw hns, inv_smul_smul₀ hne]

/-- The derivative in a complex multiple of the covariant coordinate direction gives
the ordinary photon insertion, with the frozen coefficient of minus the charge. -/
theorem electron_probe (P : Params) (Φ : Lepton.Flavors F) (f : F) (w : CVec)
    (ν : Fin 4) (lam : ℂ) (he : P.e ≠ 0) (hw : denC (Φ.mass f) 0 w ≠ 0) :
    HasDerivAt (fun s : ℝ => electron Φ f (w + s • (lam • cv (direction ν))))
      ((lam / -(P.e : ℂ)) •
        (electron Φ f w * probeVertex P ν * electron Φ f w)) 0 := by
  convert electron_derivative Φ f w (lam • cv (direction ν)) hw using 1
  simp only [slash_complex_smul, slash_direction, probeVertex, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ← neg_smul]
  congr 1
  have hne : (P.e : ℂ) ≠ 0 := ofReal_ne_zero.mpr he
  field_simp

/-- A graded kinetic counterterm has derivative equal to its contact photon vertex
with field-renormalization coefficient d₂, with the same minus-charge factor. -/
theorem kinetic_probe (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (f : F) (k : ℕ) (w : CVec) (ν : Fin 4) (lam : ℂ) (he : P.e ≠ 0) :
    HasDerivAt (fun s : ℝ => kineticVertex P Φ D f k (w + s • (lam • cv (direction ν))))
      ((lam / -(P.e : ℂ)) •
        (((P.e ^ (2 * (k + 1)) * D.d₂ f k : ℝ) : ℂ) • probeVertex P ν)) 0 := by
  let d : ℂ := ((P.e ^ (2 * (k + 1)) * D.d₂ f k : ℝ) : ℂ)
  let c := kineticVertex P Φ D f k w
  let A := (-I) • (d • (lam • gamma ν))
  have h (s : ℝ) :
      kineticVertex P Φ D f k (w + s • (lam • cv (direction ν))) = c + s • A := by
    simp only [kineticVertex, Polarization.slash_add_complex, slash_real_smul,
      slash_complex_smul, slash_direction, smul_add, smul_comm d s, smul_comm (-I) s, c, A, d]
    abel
  have hh := ((hasDerivAt_id' (0 : ℝ)).smul_const A).const_add c
  simp only [one_smul] at hh
  rw [show (fun s : ℝ => kineticVertex P Φ D f k (w + s • (lam • cv (direction ν)))) =
    fun s => c + s • A from funext h]
  have heq : A = (lam / -(P.e : ℂ)) • (d • probeVertex P ν) := by
    simp only [A, probeVertex, smul_smul]
    congr 1
    have hne : (P.e : ℂ) ≠ 0 := ofReal_ne_zero.mpr he
    field_simp
  rw [← heq]
  exact hh

end

end QED.Textbook.Insertion

end
