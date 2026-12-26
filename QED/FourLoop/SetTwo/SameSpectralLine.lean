/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameSpectralChart
public import QED.FourLoop.SetTwo.SameJoint

/-!
# A quantitative one-flavour line bound and uniform heavy-regulator error
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
variable {s t x : ℝ}

open QFT.Corner (J lambdaRoot inside)
open QED.ChainPilot.Insert (vertex_size ratio_half)

namespace Spectral
variable {z w a b : ℝ}

theorem oneLine_int (hs : 0 < s) (hx : x ∈ J) : Integrable (oneLine s x) μ := by
  have hh : Measurable (oneLine s x) := by
    unfold oneLine line weight change setCKSpecMass setCKSpecRho
    fun_prop
  refine (integrable_const (μ:=μ) (4 * fourth (setCKQ x) / fourth s)).mono'
    hh.aestronglyMeasurable (inside.mono fun z hz => ?_)
  rw [Real.norm_of_nonneg (single_nn hs hx hz)]
  exact single hs hx hz

theorem line_value (hs : 0 < s) (hx : x ∈ J) :
    bubble s x = ∫ z, oneLine s x z ∂μ := by
  have hh := QFT.Corner.reparam (f:=line s x) (h:=change) (d:=fun z => -(4*z^3))
    (fun z _ => derivative z) injective onto
    (show ∀ z ∈ J, |-(4*z^3)| * line s x (change z) = oneLine s x z from by
      intro z hz
      rw [abs_neg,abs_of_nonneg (by have := hz.1; positivity : 0 ≤ 4*z^3)]
      rfl) (oneLine_int hs hx)
  exact (piHat_div_eq (qnn hx) hs).trans hh.2.1

theorem bubble_bound (hs : 0 < s) (hx : x ∈ J) :
    bubble s x ≤ 4 * fourth (setCKQ x) / fourth s := by
  rw [line_value hs hx]
  refine (integral_mono_ae (oneLine_int hs hx) (integrable_const _) (inside.mono
    fun _ hz => single hs hx hz)).trans_eq ?_
  simp [μ]

theorem delta_bound (hx : x ∈ J) :
    setCDeltaAlpha x ≤ 4 * fourth (setCKQ x) := by
  simpa [bubble,setCDeltaAlpha,setCKQ,fourth] using bubble_bound (s:=1) one_pos hx

theorem cost_bound (hs : 1 ≤ s) (hx : x ∈ J) :
    cost s x ≤ lambdaRoot x * (16 / fourth s) := by
  have hh := bounded hs hx
  have ha := delta_bound hx
  have hb := bubble_bound (zero_lt_one.trans_le hs) hx
  rw [cost_eq hs hx]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) hb hh.1
    (mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (fourth_nn _)))).trans_eq ?_
  unfold lambdaRoot
  rw [← fourth_sq]
  ring

theorem escape (hs : 1 ≤ s) : tailMass s ≤ 6528 / fourth s := by
  have hi : Integrable (cost s) μ := (product_int le_rfl hs).abs
  refine (integral_mono_ae hi (vertex_size.1.mul_const (16 / fourth s))
    (inside.mono fun _ hx => cost_bound hs hx)).trans ?_
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right vertex_size.2 (div_nonneg (by norm_num) (fourth_nn _))).trans_eq
    (by ring)

/-- The mass estimate is uniform even where the individual PV weights are unbounded. -/
theorem uniform_mass (R : PV) (ha : 0 < a) (hab : a ≤ b) :
    |R.marked a b - ∫ x, scalar x * dressing a b x ∂μ| ≤
      2 * (6528 / fourth R.a + 6528 / fourth R.b) :=
  (R.uniform ha hab).trans (mul_le_mul_of_nonneg_left
    (add_le_add (escape R.ha) (escape R.hb)) (by norm_num))


end Spectral

end
end QED.ChainPilot.Same
end
