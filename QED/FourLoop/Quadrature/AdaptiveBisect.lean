/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.AdaptiveCube

/-!
# Integrate an adaptive bisection with the exact weight of each half
-/

@[expose] public section

open MeasureTheory Filter Topology
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint continuous_simplexPoint ae_simplexPoint_ne_zero)
namespace QFT.PowerSimplex
noncomputable section
variable {n : ℕ}
namespace Adaptive
open Matrix
variable (i : Fin n) (b : Bool) (x : Point n)

def diagonalMap : Point n →L[ℝ] Point n :=
  (diagonal (fun j => if j = i then 1/2 else 1 : Fin n → ℝ)).toLin'.toContinuousLinearMap

theorem diagonalApply (j : Fin n) : diagonalMap i x j = (if j = i then 1/2 else 1) * x j := by
  change (diagonal (fun j => if j = i then 1/2 else 1 : Fin n → ℝ)).toLin' x j = _
  rw [toLin'_apply,mulVec_diagonal]

theorem diagonalDet : (diagonalMap i).det = 1/2 := by
  change LinearMap.det (diagonal (fun j => if j = i then 1/2 else 1 : Fin n → ℝ)).toLin' = _
  rw [LinearMap.det_toLin',det_diagonal]
  simp

theorem affine : piece i b x = diagonalMap i x + piece i b 0 := by
  funext j
  simp only [Pi.add_apply,diagonalApply,piece,Pi.zero_apply]
  split_ifs <;> ring

theorem piece_deriv : HasFDerivAt (piece i b) (diagonalMap i) x := by
  rw [show piece i b = fun x => diagonalMap i x + piece i b 0 from funext (affine i b)]
  exact (diagonalMap i).hasFDerivAt.add_const _

def mean (f : Point n → ℂ) := ∫ x in cube n, f x

theorem square_volume : volume.real (cube n) = 1 := by
  simp [Measure.real,cube,Real.volume_Icc_pi]

theorem side_integral (f : Point n → ℂ) :
    (∫ x in side i b, f x) = mean (f ∘ piece i b) / 2 := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (compact (n:=n)).measurableSet (f:=piece i b) (f':=fun _ => diagonalMap i)
    (fun _ _ => (piece_deriv i b _).hasFDerivWithinAt) (piece_inj i b).injOn f
  rw [side,h,diagonalDet,abs_of_pos (by norm_num),integral_smul,Complex.real_smul,mean]
  simp only [Function.comp_apply,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

variable {f : Point n → ℂ}
theorem half_continuous (hc : ContinuousOn f (cube n)) : ContinuousOn (f ∘ piece i b) (cube n) :=
  hc.comp (piece_continuous _ _).continuousOn (fun _ hx => piece_maps _ _ hx)

theorem split_mean (hc : ContinuousOn f (cube n)) :
    mean f = (mean (f ∘ piece i false) + mean (f ∘ piece i true))/2 := by
  have hh (b : Bool) : IntegrableOn f (side i b) :=
    (hc.mono (by rintro _ ⟨x,hx,rfl⟩; exact piece_maps _ _ hx)).integrableOn_compact
      (compact_side _ _)
  have he := setIntegral_union₀ (split_null i) (compact_side i true).measurableSet.nullMeasurableSet
    (hh false) (hh true)
  rw [cover,side_integral,side_integral] at he
  rw [add_div]
  exact he

end Adaptive

end
end QFT.PowerSimplex
end
