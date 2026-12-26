/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerRoot
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Half-power estimates for the vertex kernel and the spectral weight
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

open QED.Chain QED.ChainProof.SetCK

def Bound (f : ℝ → ℝ) (c : ℝ) := Integrable f μ ∧ (∫ x, f x ∂μ) ≤ c

theorem root_norm {a : Panels} {f g : ℝ → ℝ} {c : ℝ} (ha : Covers a f)
    (hg : Measurable g) (hc : 0 ≤ c) (h : ∀ u ∈ J, |g u| ≤ c*|f u|/√u) :
    Bound g (204*c) := by
  let q := fun i z => g (chart i z)/2
  have hw := root_weight.mul (c*17)
  have hn (i) : ∀ᵐ z ∂μ, ‖q i z‖ ≤ c*17*(W z/√z) := by
    filter_upwards [inside] with z hz
    have hu := in_chart i hz
    have hp := Real.sqrt_pos.mpr hu.1
    have ht := Real.sqrt_pos.mpr hz.1
    have hl : z ≤ 4*chart i z := by
      cases i <;> simp only [chart,ite_true,Bool.false_eq_true,ite_false] <;> linarith [hz.1,hz.2]
    have hl' : √z ≤ √(chart i z)*2 := by
      nlinarith only [hl,Real.sq_sqrt hu.1.le,Real.sq_sqrt hz.1.le,hp,ht]
    rw [Real.norm_eq_abs,show q i z = g (chart i z)/2 by rfl,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine (div_le_div_of_nonneg_right (h _ hu) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [div_div,←mul_div_assoc,mul_assoc c 17]
    exact div_le_div₀ (by have := Wpos z;positivity)
      (mul_le_mul_of_nonneg_left ((ha.control i).size hz) hc) ht hl'
  have hi (i) := hw.1.mono' ((hg.comp (chart_meas i)).div_const (2:ℝ)).aestronglyMeasurable (hn i)
  have hh (i) : Has μ (q i) (∫ z, q i z ∂μ) := ⟨hi i,rfl⟩
  have hq (i) : (∫ z, q i z ∂μ) ≤ c*17*6 := by
    refine (Real.le_norm_self _).trans ?_
    exact (norm_integral_le_of_norm_le hw.1 (hn i)).trans_eq hw.2
  have hv := piecewise (f:=g) (hh false) (hh true) (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨hv.1,hv.2.trans_le (by linarith only [hq false,hq true])⟩

def lambdaRoot (x : ℝ) := |setCLambda x| * √(setCKQ x)
def rhoRoot (d : ℝ) := |sigma d| / √(mass d)

theorem lambda_bound {a : Panels} (ha : Covers a A) : Bound lambdaRoot 408 := by
  let f := fun z : ℝ => lambdaRoot (1-z)
  have hm : Measurable f := by
    have := lambda_meas
    unfold f lambdaRoot setCKQ
    fun_prop
  have hc : ∀ u ∈ J, |f u| ≤ 2*|A u|/√u := by
    intro u hu
    have hp := hu.1
    have hq := sub_pos.mpr hu.2
    have hr := Real.sqrt_pos.mpr hp
    simp only [f,lambdaRoot,A,setCKQ,sub_sub_cancel,Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hq.le,abs_mul,abs_abs,abs_div,abs_of_pos hq,
      abs_of_pos (show 0 < 1+u by positivity),abs_of_pos (div_pos hq hr)]
    field_simp
    nlinarith [hu.2,mul_nonneg (abs_nonneg (setCLambda (1-u))) hq.le]
  have hi := root_norm ha hm (by norm_num) hc
  have himg : (fun x : ℝ => 1-x) '' J = J := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      constructor <;> linarith [hx.1,hx.2]
    · intro ht
      exact ⟨1-t,by constructor <;> linarith [ht.1,ht.2],by ring⟩
  have hder : ∀ x ∈ J, HasDerivWithinAt (fun t : ℝ => 1-t) (-1) J x :=
    fun x _ => ((hasDerivAt_id' x).const_sub _).hasDerivWithinAt
  have hv := reparam (f:=lambdaRoot) hder (fun _ _ _ _ h₀ => sub_right_injective h₀) himg
    (fun _ _ => by rw [abs_neg,abs_one,one_mul]) hi.1
  exact ⟨hv.1,hv.2.1.trans_le (hi.2.trans_eq (by norm_num))⟩

end
end QFT.Corner
end
