/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerLinear
public import QED.FourLoop.Quadrature.CornerMatchA0
public import QED.FourLoop.Quadrature.CornerMass
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrability of the unweighted two-loop vertex factor
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

open QED.Chain QED.ChainProof.SetCK

theorem size_A (i : Bool) {z : ℝ} (hz : z ∈ J) :
    |A (chart i z)| ≤ 10^9 * (1-chart i z) * W z := by
  cases i
  · have h := a0_controls.size hz
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Wpos z).le
    change (17:ℝ) ≤ 10^9 * (1-z/2)
    linarith [hz.2]
  · refine (a1_zero hz).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Wpos z).le
    change 484000000*z ≤ 10^9 * (1-(1-z/2))
    linarith [hz.1]

theorem vertex_chart (i : Bool) {z : ℝ} (hz : z ∈ J) :
    |setCLambda (1-chart i z)/2| ≤ 10^9 * W z := by
  have h := size_A i hz
  set u := chart i z
  have hu : u ∈ J := in_chart i hz
  have hp := hu.1
  have hp' := sub_pos.mpr hu.2
  rw [A,abs_mul,abs_div,abs_of_pos hp',abs_of_pos (by positivity : 0 < 1+u)] at h
  field_simp at h
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith only [h,hu.2,Wpos z]

theorem lambda_int : Integrable setCLambda μ := by
  let f := fun z : ℝ => setCLambda (1-z)
  let g := fun i z => f (chart i z)/2
  have hh (i : Bool) : Has μ (g i) (∫ z, g i z ∂μ) := by
    have hm : Measurable (g i) := (lambda_meas.comp (measurable_const.sub (chart_meas i))).div_const (2:ℝ)
    refine ⟨(W_integral.mul (10^9)).1.mono' hm.aestronglyMeasurable ?_,rfl⟩
    filter_upwards [inside] with z hz
    rw [Real.norm_eq_abs]
    exact vertex_chart i hz
  have hi := piecewise (f:=f) (hh false) (hh true) (fun _ _ => rfl) (fun _ _ => rfl)
  have himg : (fun x : ℝ => 1-x) '' J = J := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      constructor <;> linarith [hx.1,hx.2]
    · intro ht
      exact ⟨1-t,by constructor <;> linarith [ht.1,ht.2],by ring⟩
  have hder : ∀ x ∈ J, HasDerivWithinAt (fun t : ℝ => 1-t) (-1) J x :=
    fun x _ => ((hasDerivAt_id' x).const_sub _).hasDerivWithinAt
  exact (reparam (f:=setCLambda) hder (fun _ _ _ _ h₀ => sub_right_injective h₀) himg
    (fun _ _ => by rw [abs_neg,abs_one,one_mul]) hi.1).1
end
end QFT.Corner
end
