/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changes of one coordinate with absolute convergence
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

abbrev Plane := ℝ × ℝ → ℝ

def Same (s : Set ℝ) (f g : ℝ → ℝ) :=
  IntegrableOn f s ∧ (∫ t in s, f t) = ∫ t, g t ∂μ ∧
    (∫ t in s, ‖f t‖) = ∫ t, ‖g t‖ ∂μ

theorem reparam {s : Set ℝ} {h d f g : ℝ → ℝ}
    (hd : ∀ z ∈ J, HasDerivWithinAt h (d z) J z) (hi : InjOn h J)
    (hs : h '' J = s) (he : ∀ z ∈ J, |d z| * f (h z) = g z)
    (hg : Integrable g μ) : Same s f g := by
  subst s
  have hc : (fun z => |d z| • f (h z)) =ᵐ[μ] g :=
    inside.mono fun z hz => he z hz
  unfold Same
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi]
  refine ⟨hg.congr hc.symm,integral_congr_ae hc,?_⟩
  refine setIntegral_congr_fun measurableSet_Ioo (fun z hz => ?_)
  dsimp
  rw [← he z hz,abs_mul,abs_abs]

theorem lift_second {f g : Plane} {x : ℝ}
    (hf : Measurable f) (hg : Has square g x)
    (h : ∀ r ∈ J, Integrable (fun t => g (r,t)) μ →
      Same J (fun t => f (r,t)) (fun t => g (r,t))) : Has square f x := by
  have hw : ∀ᵐ r ∂μ, Same J (fun t => f (r,t)) (fun t => g (r,t)) := by
    filter_upwards [inside,hg.1.prod_right_ae] with r hr hh
    exact h r hr hh
  have hi : Integrable f square := by
    rw [integrable_prod_iff hf.aestronglyMeasurable]
    exact ⟨hw.mono fun _ hu => hu.1,
      (integrable_prod_iff hg.1.aestronglyMeasurable |>.mp hg.1).2.congr
        (hw.mono fun _ hu => hu.2.2.symm)⟩
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi,← hg.2,integral_prod _ hg.1]
  exact integral_congr_ae (hw.mono fun _ hu => hu.2.1)

theorem Has.swap {f : Plane} {x : ℝ} (h : Has square f x) :
    Has square (fun z => f z.swap) x :=
  ⟨integrable_swap_iff.mpr h.1,(integral_prod_swap f).trans h.2⟩

theorem lift_first {f g : Plane} {x : ℝ}
    (hf : Measurable f) (hg : Has square g x)
    (h : ∀ r ∈ J, Integrable (fun t => g (t,r)) μ →
      Same J (fun t => f (t,r)) (fun t => g (t,r))) : Has square f x :=
  (lift_second (hf.comp measurable_swap) hg.swap h).swap

end
end QFT.Corner
end
