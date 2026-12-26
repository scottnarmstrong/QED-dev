/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameSpectralLine

/-!
# The regulated squared insertion as an integral over a bounded spectral square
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

variable (R : PV)
def signed (x z : ℝ) :=
  oneLine 1 x z + (R.c * oneLine R.a x z + R.d * oneLine R.b x z)

theorem signed_bound (hx : x ∈ J) (hz : z ∈ J) :
    0 ≤ signed R x z ∧ signed R x z ≤ 4 * fourth (setCKQ x) := by
  have h := R.ratio_bounds hx (mapped hz)
  have hp : 0 ≤ 4*z^3 := by have := hz.1; positivity
  have he : signed R x z =
      (4*z^3)*(line 1 x (change z) +
        (R.c * line R.a x (change z) + R.d * line R.b x (change z))) := by
    unfold signed oneLine
    ring
  rw [he]
  refine ⟨mul_nonneg hp h.1,(mul_le_mul_of_nonneg_left h.2 hp).trans ?_⟩
  simpa [fourth,oneLine] using single one_pos hx hz

theorem spectral_value (hx : x ∈ J) : (∫ z, signed R x z ∂μ) = R.pol x := by
  have ha := zero_lt_one.trans_le R.ha
  have hb := zero_lt_one.trans_le R.hb
  have hi := (oneLine_int ha hx).const_mul R.c
  have hj := (oneLine_int hb hx).const_mul R.d
  rw [R.pol_eq,show setCDeltaAlpha x = bubble 1 x by simp [bubble,setCDeltaAlpha,setCKQ],
    line_value one_pos hx,line_value ha hx,line_value hb hx]
  have hk : Integrable (fun z => R.c * oneLine R.a x z + R.d * oneLine R.b x z) μ :=
    hi.add hj
  unfold signed
  rw [integral_add (oneLine_int one_pos hx) hk,integral_add hi hj,integral_const_mul,
    integral_const_mul]

def integrand (a b x : ℝ) (p : ℝ × ℝ) :=
  setCLambda x * (signed R x p.1 * signed R x p.2) * dressing a b x

def response (a b : ℝ) (p : ℝ × ℝ) := ∫ x, integrand R a b x p ∂μ

theorem major (ha : 0 < a) (hab : a ≤ b) (hx : x ∈ J) {p : ℝ × ℝ}
    (hp : p.1 ∈ J ∧ p.2 ∈ J) : ‖integrand R a b x p‖ ≤ 16 * lambdaRoot x := by
  obtain ⟨hu,hu'⟩ := signed_bound R hx hp.1
  obtain ⟨hv,hv'⟩ := signed_bound R hx hp.2
  apply (absorb ha hab hx _).trans
  rw [norm_mul,Real.norm_of_nonneg (mul_nonneg hu hv),Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hu' hv' hv (hu.trans hu'))
    (abs_nonneg _)).trans_eq ?_
  unfold lambdaRoot
  rw [← fourth_sq]
  ring

theorem absolute (ha : 0 < a) (hab : a ≤ b) :
    Integrable (Function.uncurry (integrand R a b)) (μ.prod ν) := by
  have hm : Measurable (Function.uncurry (integrand R a b)) := by
    apply Measurable.mul _ ((dressing_meas a b).comp measurable_fst)
    apply Measurable.mul (QFT.Corner.lambda_meas.comp measurable_fst)
    unfold signed oneLine change line weight setCKSpecMass setCKSpecRho setCKQ
    fun_prop
  have hx := (Measure.quasiMeasurePreserving_fst (ν:=ν)).tendsto_ae.eventually inside
  have hp := (Measure.quasiMeasurePreserving_snd (μ:=μ)).tendsto_ae.eventually ae_square
  exact ((vertex_size.1.const_mul 16).comp_fst ν).mono' hm.aestronglyMeasurable
    ((hx.and hp).mono fun _ h => major R ha hab h.1 h.2)

theorem response_bound (ha : 0 < a) (hab : a ≤ b) {p : ℝ × ℝ}
    (hp : p.1 ∈ J ∧ p.2 ∈ J) : ‖response R a b p‖ ≤ 6528 := by
  refine (norm_integral_le_of_norm_le (vertex_size.1.const_mul 16)
    (inside.mono fun _ hx => major R ha hab hx hp)).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left vertex_size.2 (by norm_num : (0:ℝ) ≤ 16)).trans_eq
    (by norm_num)

theorem formula (ha : 0 < a) (hab : a ≤ b) :
    Integrable (response R a b) ν ∧ (∫ p, response R a b p ∂ν) = R.marked a b := by
  have h := absolute R ha hab
  refine ⟨h.integral_prod_right,(integral_prod_symm _ h).symm.trans
    ((integral_prod _ h).trans ?_)⟩
  refine integral_congr_ae (inside.mono fun x hx => ?_)
  change (∫ p, integrand R a b x p ∂ν) = R.physical x * dressing a b x
  simp only [integrand,ν,integral_mul_const,integral_const_mul,
    integral_prod_mul (μ:=μ) (ν:=μ) (signed R x) (signed R x),spectral_value R hx,
    PV.physical,sq]


end Spectral

end
end QED.ChainPilot.Same
end
