/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameKernel

/-!
# Absolute integrability of the two spectral parameters together with the outer variable
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
variable {s t x : ℝ}

abbrev ν := μ.prod μ

def line (s x v : ℝ) := setCKSpecRho v * weight (s * setCKSpecMass v) x
def bubble (s x : ℝ) := piHat (setCKQ x / s)
def joint (s t x : ℝ) (v : ℝ × ℝ) := setCLambda x * (line s x v.1 * line t x v.2)
def kernel (s t : ℝ) (v : ℝ × ℝ) := (setCKSpecRho v.1 * setCKSpecRho v.2) *
  divided (s * setCKSpecMass v.1) (t * setCKSpecMass v.2)

theorem ae_square : ∀ᵐ v ∂ν, v.1 ∈ Ioo (0:ℝ) 1 ∧ v.2 ∈ Ioo (0:ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
    (ae_restrict_mem measurableSet_Ioo)).and
      (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioo))

theorem line_nn (hs : 0 < s) (hx : x ∈ Ioo (0:ℝ) 1) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    0 ≤ line s x v := mul_nonneg (setCKSpecRho_nonneg hv) (wt (mul_pos hs (setCKSpecMass_pos hv)) hx).1

theorem both (hs : 0 < s) (ht : 0 < t) (hx : x ∈ Ioo (0:ℝ) 1) :
    Integrable (joint s t x) ν :=
  (((integrableOn_specScale (qnn hx) hs).mul_prod (integrableOn_specScale (qnn hx) ht))).const_mul _

theorem inner (hs : 0 < s) (ht : 0 < t) (hx : x ∈ Ioo (0:ℝ) 1) :
    (∫ v, joint s t x v ∂ν) = setCLambda x * (bubble s x * bubble t x) := by
  simp only [joint,ν,integral_const_mul,
    integral_prod_mul (μ:=μ) (ν:=μ) (line s x) (line t x),bubble]
  rw [piHat_div_eq (qnn hx) hs,piHat_div_eq (qnn hx) ht]
  rfl

theorem inner_norm (hs : 0 < s) (ht : 0 < t) (hx : x ∈ Ioo (0:ℝ) 1) :
    (∫ v, ‖joint s t x v‖ ∂ν) = |setCLambda x| * (bubble s x * bubble t x) := by
  rw [bubble,bubble,piHat_div_eq (qnn hx) hs,piHat_div_eq (qnn hx) ht,
    ← integral_prod_mul,← integral_const_mul]
  refine integral_congr_ae (ae_square.mono fun v hv => ?_)
  change ‖joint s t x v‖ = |setCLambda x| * (line s x v.1 * line t x v.2)
  rw [joint,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (line_nn hs hx hv.1) (line_nn ht hx hv.2))]

theorem bounded (hs : 1 ≤ s) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 ≤ bubble s x ∧ bubble s x ≤ setCDeltaAlpha x := by
  have hn := div_nonneg (qnn hx) (zero_le_one.trans hs)
  exact ⟨piHat_nonneg_spec hn,piHat_mono_spec hn (div_le_self (qnn hx) hs)⟩

theorem absolute (hs : 1 ≤ s) (ht : 1 ≤ t) :
    Integrable (Function.uncurry (joint s t)) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (Function.uncurry (joint s t)) (μ.prod ν) := by
    refine aestronglyMeasurable_setCLambda.comp_fst.mul
      (Measurable.aestronglyMeasurable (show Measurable fun z : ℝ × ℝ × ℝ =>
        line s z.1 z.2.1 * line t z.1 z.2.2 from ?_))
    unfold line weight setCKQ setCKSpecMass setCKSpecRho
    fun_prop
  have hs' := zero_lt_one.trans_le hs
  have ht' := zero_lt_one.trans_le ht
  refine (integrable_prod_iff hm).mpr ⟨(ae_restrict_mem measurableSet_Ioo).mono
    fun x hx => both hs' ht' hx,?_⟩
  refine scalar_formula.1.norm.mono' hm.norm.integral_prod_right' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  change ‖∫ v, ‖joint s t x v‖ ∂ν‖ ≤ ‖scalar x‖
  have hb := bounded hs hx
  have hc := bounded ht hx
  rw [inner_norm hs' ht' hx,Real.norm_of_nonneg
    (mul_nonneg (abs_nonneg _) (mul_nonneg hb.1 hc.1)),scalar,norm_mul,norm_pow,Real.norm_eq_abs,
    Real.norm_of_nonneg (hb.1.trans hb.2),sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hb.2 hc.2 hc.1 (hb.1.trans hb.2)) (abs_nonneg _)

end
end QED.ChainPilot.Same
end
