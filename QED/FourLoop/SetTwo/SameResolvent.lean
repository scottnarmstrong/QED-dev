/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameClosed
public import QED.ChainProof.SetCRegDispPV
public import QED.Chain.ChainBLimit

/-!
# The derivative of the massive two-loop kernel handles equal masses
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
variable {s t x : ℝ}

abbrev μ := volume.restrict (Ioo (0:ℝ) 1)

def weight (t x : ℝ) := setCKQ x / (setCKQ x + t)
def triple (s t x : ℝ) := setCLambda x * (weight s x * weight t x)
def scaled (t x : ℝ) := t * (setCLambda x * weight t x)
def lift (t : ℝ) := t * setCKKernelPairSum t

theorem qnn (hx : x ∈ Ioo (0:ℝ) 1) : 0 ≤ setCKQ x := setCKQ_nonneg ⟨hx.1.le,hx.2.le⟩

theorem wt (ht : 0 < t) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 ≤ weight t x ∧ weight t x ≤ 1 :=
  ⟨div_nonneg (qnn hx) (add_nonneg (qnn hx) ht.le),
    (div_le_one (add_pos_of_nonneg_of_pos (qnn hx) ht)).mpr (le_add_of_nonneg_right ht.le)⟩

theorem scaled_int (ht : 0 < t) : Integrable (scaled t) μ :=
  (integrableOn_setCLambda_mul ht).const_mul _

theorem lift_eq (ht : 0 < t) : lift t = ∫ x, scaled t x ∂μ := by
  rw [lift,isSetCKStieltjes_proved t ht,setCKStieltjes,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  rfl

theorem scaled_derivative (ht : 0 < t) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => scaled u x) (triple t t x) t := by
  have hp := add_pos_of_nonneg_of_pos (qnn hx) ht
  have hh := (hasDerivAt_const t (setCKQ x)).div ((hasDerivAt_id' t).const_add (setCKQ x)) hp.ne'
  refine ((hasDerivAt_id' t).mul (hh.const_mul (setCLambda x))).congr_deriv ?_
  simp only [triple,weight,Pi.div_apply]
  field_simp
  ring

theorem triple_meas (s t : ℝ) : AEStronglyMeasurable (triple s t) μ := by
  refine aestronglyMeasurable_setCLambda.mul (Measurable.aestronglyMeasurable ?_)
  unfold weight setCKQ; fun_prop

theorem triple_le (ht : 0 < t) (hx : x ∈ Ioo (0:ℝ) 1) :
    ‖triple s t x‖ ≤ ‖setCLambda x * weight s x‖ := by
  rw [triple,← mul_assoc,norm_mul,Real.norm_eq_abs (weight _ _),abs_of_nonneg (wt ht hx).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (wt ht hx).2

theorem triple_int (hs : 0 < s) (ht : 0 < t) : Integrable (triple s t) μ :=
  (integrableOn_setCLambda_mul hs).norm.mono' (triple_meas _ _)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx => triple_le ht hx)

theorem lift_deriv (ht : 0 < t) :
    HasDerivAt lift (∫ x, triple t t x ∂μ) t := by
  have ht' := half_pos ht
  have hs := lt_mem_nhds (show t/2 < t from half_lt_self ht)
  have hg := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=scaled) (F':=fun t => triple t t) (μ:=μ) hs
    ((lt_mem_nhds ht : Ioi 0 ∈ 𝓝 t).mono fun _ hu => (scaled_int hu).aestronglyMeasurable)
    (scaled_int ht) (triple_meas t t) ?_ (integrableOn_setCLambda_mul ht').norm ?_
  · exact hg.2.congr_of_eventuallyEq (show lift =ᶠ[𝓝 t] _ from
      (eventually_gt_nhds ht).mono fun _ hu => lift_eq hu)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    intro u hu
    have hv : t/2 < u := hu
    refine (triple_le (ht'.trans hv) hx).trans ?_
    rw [norm_mul,norm_mul,Real.norm_eq_abs (weight _ _),abs_of_nonneg (wt (ht'.trans hv) hx).1]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (div_le_div_of_nonneg_left (qnn hx) (add_pos_of_nonneg_of_pos (qnn hx) ht')
      (add_le_add_right hv.le _)).trans (le_abs_self _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact fun _ hu => scaled_derivative (ht'.trans hu) hx

end
end QED.ChainPilot.Same
end
