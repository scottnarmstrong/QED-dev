/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CubatureChart
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact cancellation of the projective Jacobian
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open MeasureTheory QFT.Slopes
open Matrix
namespace QFT.Cubature
noncomputable section

variable {n k r d e : ℕ} {x y : Point n} {g : Point n → ℝ} {f : Point n → ℂ}
variable {B a C : ℝ} {p q : Terms n}

def outer (x : Point n) :=
  (scaleP x)⁻¹ • ((1 : Matrix (Fin n) (Fin n) ℝ) +
    replicateCol Unit x * replicateRow Unit (fun _ => -(scaleP x)⁻¹))

def differential (x : Point n) : Point n →L[ℝ] Point n :=
  (outer x).toLin'.toContinuousLinearMap

theorem action (x v : Point n) (i : Fin n) :
    differential x v i = (scaleP x)⁻¹ * (v i + x i * (-(scaleP x)⁻¹ * ∑ j, v j)) := by
  change (outer x).toLin' v i = _
  rw [toLin'_apply,outer,smul_mulVec,add_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul,
    Pi.add_apply,← mulVec_mulVec]
  simp [mulVec,dotProduct,Finset.mul_sum]

theorem diff (hx : x ∈ orthant n) : HasFDerivAt chart (differential x) x := by
  have hp (i : Fin n) := hasFDerivAt_apply (𝕜:=ℝ) i x
  have ha := (HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hp i)).add_const 1
  rw [show (fun y : Point n => (∑ i, y i) + 1) = scaleP from (funext expand).symm] at ha
  have hr := (hasDerivAt_inv (positive hx).ne').comp_hasFDerivAt x ha
  refine hasFDerivAt_pi'.mpr fun i => ?_
  have hc := (hp i).fun_mul hr
  simp only [chart_apply,div_eq_mul_inv]
  simp only [Function.comp_def] at hc
  convert hc using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    _root_.add_apply,_root_.smul_apply,_root_.sum_apply,smul_eq_mul,action]
  ring

theorem determinant (hx : x ∈ orthant n) :
    (differential x).det = (scaleP x ^ (n+1))⁻¹ := by
  change LinearMap.det (outer x).toLin' = _
  rw [LinearMap.det_toLin',outer,det_smul,Fintype.card_fin,
    det_one_add_replicateCol_mul_replicateRow,dotProduct,← Finset.mul_sum,inv_pow,pow_succ]
  have := positive hx
  field_simp
  rw [expand]
  ring

def project (f : Point n → ℂ) (x : Point n) :=
  (scaleP x ^ (n+1))⁻¹ • f (chart x)

theorem corrected (f : Point n → ℂ) (hx : x ∈ orthant n) :
    |(differential x).det| • f (chart x) = project f x := by
  have := positive hx
  rw [determinant hx,abs_of_pos (by positivity),project]

theorem integrate (f : Point n → ℂ) :
    (∫ x in simplexSet n, f x) = ∫ y in orthant n, project f y := by
  rw [setIntegral_congr_set ae_inside.symm,← range_chart,
    integral_image_eq_integral_abs_det_fderiv_smul volume orthant_open.measurableSet
      (f':=differential) (fun _ hx => (diff hx).hasFDerivWithinAt) one_to_one f]
  exact setIntegral_congr_fun orthant_open.measurableSet fun _ hx => corrected f hx

theorem integrable (hf : IntegrableOn f (simplexSet n)) :
    IntegrableOn (project f) (orthant n) := by
  have hr := hf.mono_set subset
  rw [← range_chart,integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    orthant_open.measurableSet (f':=differential)
    (fun _ hx => (diff hx).hasFDerivWithinAt) one_to_one] at hr
  exact hr.congr_fun (fun _ hx => corrected f hx) orthant_open.measurableSet

end
end QFT.Cubature
end
