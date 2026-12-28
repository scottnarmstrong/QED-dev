/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.EuclideanForm
public import QED.FourLoop.LoopA.HeavyTable
import QED.FourLoop.LoopA.HeavyPath

/-!
# Group IV(a): the light-by-light coefficient with a massive photon

* `tendsto_target`: **the light-by-light coefficient with one photon of the squared mass `T`** is
  the limit `d → 4` of the target, up to the factor `-48`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open QED.Algebra.RowCert (sideVal)
open QED.TotalProof.Lbl
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.LoopA

/-- **The light-by-light coefficient with one photon of the squared mass `T > 0`** is the limit of
the target as `d` tends to `4`, up to the factor `-48`. -/
theorem tendsto_target {T : ℝ} (hT : 0 < T) :
    Tendsto (fun d : ℝ => (sideVal (lab d T) T ((d : ℂ) - 4) target).re) toFour
      (𝓝 (-48 * heavyLbl T)) := by
  have hπ := Real.pi_ne_zero
  have key (F : Fin 2) : Tendsto (fun d => (∑ i, valA F T d i).re) toFour
      (𝓝 ((Real.pi ^ 8)⁻¹ *
        (-(Real.pi ^ 4 / 4) * ∫ k, euclidWith (heavyPh F T) 1 k))) := by
    have h := tendsto_finsetSum Finset.univ fun i _ => tendsto_valA F hT i
    rw [← Finset.mul_sum] at h
    have h1 := (Complex.continuous_re.tendsto _).comp h
    rwa [Complex.re_ofReal_mul, integral_heavyMean F hT] at h1
  have h := (((key 0).const_mul 2).add (key 1)).const_mul (-(1 / 16))
  have e0 : heavyPh 0 T = heavyOuter T := rfl
  have e1 : heavyPh 1 T = heavyMiddle T := rfl
  have hv : -48 * heavyLbl T = -(1 / 16) * (2 * ((Real.pi ^ 8)⁻¹ *
      (-(Real.pi ^ 4 / 4) * ∫ k, euclidWith (heavyPh 0 T) 1 k)) + (Real.pi ^ 8)⁻¹ *
        (-(Real.pi ^ 4 / 4) * ∫ k, euclidWith (heavyPh 1 T) 1 k)) := by
    rw [heavyLbl_eq_outer_middle hT.le, e0, e1]
    field_simp
    ring
  rw [hv]
  refine h.congr fun d => ?_
  have h2 := congrArg Complex.re (sum_valA_target T d)
  have c2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have c16 : (-16 : ℂ) = ((-16 : ℝ) : ℂ) := by norm_num
  rw [Complex.add_re, c2, c16, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h2
  linarith

end QED.FourLoop.LoopA

end
