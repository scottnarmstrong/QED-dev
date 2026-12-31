module

public import QED.FourLoop.MuonTau.ComplexVertex
public import QED.FourLoop.MuonTau.IbStrip
public import QED.FourLoop.MuonTau.PolarizationTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Strip bounds for the signed vertex quadratures -/

@[expose] public section

open Complex Set MeasureTheory Filter Topology Asymptotics
open QED.Quadrature.Strip QED.TotalProof.LeptonInt QED.TotalProof.VPNum
open scoped Real

namespace QED.FourLoop.MuonTau

noncomputable section

private theorem photon_argument_le {y p : ℝ} (hy : y ∈ Icc 0 1) :
    y ^ 2 * (logistic p ^ 2 / (1 - logistic p)) ≤ Real.exp (2*p) ∧
    y ^ 2 * (logistic p ^ 2 / (1 - logistic p)) ≤ Real.exp p := by
  have hx := logistic_mem p
  have h : y ^ 2 ≤ 1 := pow_le_one₀ hy.1 hy.2
  have he : logistic p ^ 2 / (1 - logistic p) = Real.exp p ^ 2 / (1 + Real.exp p) := by
    rw [logistic_one_sub]
    unfold logistic
    field_simp
  rw [he]
  have h0 : 0 ≤ Real.exp p ^ 2 / (1 + Real.exp p) := by positivity
  have h1 := mul_le_of_le_one_left h0 h
  constructor
  · refine h1.trans ?_
    rw [show Real.exp (2*p) = Real.exp p ^ 2 by simpa using Real.exp_nat_mul p 2]
    exact div_le_self (by positivity) (by linarith [Real.exp_pos p])
  · refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_pos p]

private theorem p_left {a p : ℝ} (ha : a ∈ Icc 0 1) : bubble a (logistic p) ≤ Real.exp (2*p) := by
  have hw : 0 < 1 - logistic p := by linarith [(logistic_mem p).2]
  have h := piHatTwo_le_div (show 0 ≤ a^2*(logistic p ^ 2/(1-logistic p)) by positivity)
  unfold bubble
  linarith [(photon_argument_le (p := p) ha).1, Real.exp_pos (2*p)]

private theorem p_right {a p : ℝ} (ha : a ∈ Icc 0 1) (hp : 0 ≤ p) : bubble a (logistic p) ≤ Real.exp (p/2) := by
  have hw : 0 < 1 - logistic p := by linarith [(logistic_mem p).2]
  have h := piHatTwo_le_log (show 0 ≤ a^2*(logistic p ^ 2/(1-logistic p)) by positivity)
  have hh : Real.log (1 + a^2*(logistic p ^ 2/(1-logistic p))) ≤ Real.log (1 + Real.exp p) :=
    Real.log_le_log (by positivity) (by linarith [(photon_argument_le (p := p) ha).2])
  have hl : Real.log (1 + Real.exp p) ≤ 1 + p := by
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have he : 1 ≤ Real.exp p := by simpa using Real.exp_le_exp.mpr hp
    nlinarith [Real.exp_one_gt_two, mul_nonneg (sub_nonneg.2 he) (sub_nonneg.2 Real.exp_one_gt_two.le)]
  unfold bubble
  linarith [Real.add_one_le_exp (p/2)]

private theorem q_left {a p : ℝ} (ha : a ∈ Icc 0 1) : polarization a (logistic p) ≤ Real.exp (2*p) := by
  unfold polarization
  have hw : 0 < 1 - logistic p := by linarith [(logistic_mem p).2]
  exact (piHatFour_le_linear (by positivity)).trans (photon_argument_le ha).1

private theorem q_right {a p : ℝ} (ha : a ∈ Icc 0 1) : polarization a (logistic p) ≤ 768 * Real.exp (p/4) := by
  unfold polarization
  have hw : 0 < 1 - logistic p := by linarith [(logistic_mem p).2]
  refine (piHatFour_le_quarter (by positivity)).trans ?_
  rw [show Real.exp (p/4) = Real.exp p ^ (1/4:ℝ) by rw [Real.rpow_def_of_pos (Real.exp_pos p), Real.log_exp]; congr 1; ring]
  gcongr
  exact (photon_argument_le ha).2

private theorem p_log {a p : ℝ} (ha : a ∈ Icc 0 1) (hp : 0 ≤ p) :
    bubble a (logistic p) ≤ 1+p := by
  have hw : 0 < 1-logistic p := by linarith [(logistic_mem p).2]
  have h := piHatTwo_le_log (show 0 ≤ a^2*(logistic p^2/(1-logistic p)) by positivity)
  have hh : Real.log (1+a^2*(logistic p^2/(1-logistic p))) ≤ Real.log (1+Real.exp p) :=
    Real.log_le_log (by positivity) (by linarith [(photon_argument_le (p := p) ha).2])
  have hl : Real.log (1+Real.exp p) ≤ 1+p := by
    rw [Real.log_le_iff_le_exp (by positivity),Real.exp_add]
    have he : 1 ≤ Real.exp p := by simpa using Real.exp_le_exp.mpr hp
    nlinarith [Real.exp_one_gt_two,mul_nonneg (sub_nonneg.2 he) (sub_nonneg.2 Real.exp_one_gt_two.le)]
  unfold bubble
  linarith

private theorem p_le_exp {a p : ℝ} (ha : a ∈ Icc 0 1) :
    bubble a (logistic p) ≤ Real.exp p := by
  have hw : 0 < 1-logistic p := by linarith [(logistic_mem p).2]
  have h := piHatTwo_le_div (show 0 ≤ a^2*(logistic p^2/(1-logistic p)) by positivity)
  unfold bubble
  linarith [(photon_argument_le (p := p) ha).2, Real.exp_pos p]

/-- The vertex weight including the logistic Jacobian. -/
def stripVertexBase (z : ℂ) : ℂ := velocityC z*complementC z*stripVertex z

private theorem stripVertexBase_eq {z : ℂ} (hz : innerStrip z) :
    stripVertexBase z =
      complementC z/(exp z)*complexKernM (complementC z) -
      (23/18)*velocityC z*complementC z -
      2*velocityC z*(complementC z)^2*stripInsertion spectralWeightTwo 1 z := by
  have hD : 1+exp z ≠ 0 := by intro h; have hh := (logistic_den_bounds hz).1; rw [h,norm_zero] at hh; linarith
  unfold stripVertexBase stripVertex velocityC complementC
  have he := exp_ne_zero z
  field_simp

theorem stripVertexBase_bound {z : ℂ} (hz : |z.im| ≤ 6/5) :
    ‖stripVertexBase z‖ ≤ 3010*(1+|z.re|)*Real.exp (-z.re) := by
  have hs : innerStrip z := by unfold innerStrip; linarith
  have hv := (velocityC_bounds hs).1.le
  have hw := complementC_bounds hs
  have hw1 := hw.1.le
  have hw2 := hw.2
  have hK := complexKernM_bound hz
  have hp := (norm_stripTwo_le 1 hz).trans (mul_le_mul_of_nonneg_left (p_le_exp (by norm_num)) (by norm_num : 0 ≤ (4:ℝ)))
  rw [stripVertexBase_eq hs]
  have h1 : ‖complementC z/exp z*complexKernM (complementC z)‖ ≤ 3000*(1+|z.re|)*Real.exp (-z.re) := by
    rw [norm_mul,norm_div,norm_exp]
    calc
      _ ≤ (1/Real.exp z.re)*(3000*(1+|z.re|)) := by gcongr
      _ = _ := by rw [Real.exp_neg,one_div]; ring
  have h2 : ‖(23/18:ℂ)*velocityC z*complementC z‖ ≤ 2*Real.exp (-z.re) := by
    rw [norm_mul,norm_mul,show ‖(23/18:ℂ)‖=23/18 by norm_num]
    calc
      _ ≤ (23/18:ℝ)*1*Real.exp (-z.re) := by gcongr
      _ ≤ _ := by gcongr <;> norm_num
  have h3 : ‖2*velocityC z*(complementC z)^2*stripInsertion spectralWeightTwo 1 z‖ ≤ 8*Real.exp (-z.re) := by
    rw [norm_mul,norm_mul,norm_mul,norm_pow,show ‖(2:ℂ)‖=2 by norm_num]
    calc
      _ ≤ (2:ℝ)*1*Real.exp (-z.re)^2*(4*Real.exp z.re) := by gcongr
      _ = _ := by rw [Real.exp_neg]; field_simp; ring
  refine (norm_sub_le_of_le (norm_sub_le_of_le h1 h2) h3).trans ?_
  nlinarith [mul_nonneg (abs_nonneg z.re) (Real.exp_pos (-z.re)).le]

/-- A choice between the two-loop and ordered two-bubble signed insertions. -/
inductive VertexProduct where
  | Q (a : ℝ)
  | PP (a b : ℝ)

def VertexProduct.Valid : VertexProduct → Prop
  | .Q a => a ∈ Icc 0 1
  | .PP a b => a ∈ Icc 0 1 ∧ b ∈ Icc 0 1

/-- Holomorphic signed outer product. -/
def stripVertexProduct (c : VertexProduct) (z : ℂ) : ℂ :=
  stripVertexBase z * match c with
    | .Q a => stripInsertion spectralWeightFour a z
    | .PP a b => stripInsertion spectralWeightTwo a z * stripInsertion spectralWeightTwo b z

/-- The exact real integrand. -/
def vertexProduct (c : VertexProduct) (x : ℝ) : ℝ :=
  vertexWeight x * match c with
  | .Q a => polarization a x
  | .PP a b => bubble a x*bubble b x

theorem stripVertexProduct_real (c : VertexProduct) (p : ℝ) :
    stripVertexProduct c (p:ℂ) = (logistic p*(1-logistic p)*vertexProduct c (logistic p):ℝ) := by
  unfold stripVertexProduct stripVertexBase vertexProduct
  rw [velocityC_real,complementC_real,stripVertex_real]
  cases c <;> simp only [stripInsertion_four_real,stripInsertion_two_real] <;> push_cast <;> ring

theorem stripVertexProduct_diff (c : VertexProduct) {z : ℂ} (hz : |z.im| < 6/5) :
    DifferentiableAt ℂ (stripVertexProduct c) z := by
  have hs : innerStrip z := by unfold innerStrip; linarith
  have hV := ((velocityC_diff hs).mul (complementC_diff hs)).mul (stripVertex_diff hz)
  cases c with
  | Q a => exact hV.mul (stripInsertion_differentiable spectralWeightFour_integrable a hz)
  | PP a b => exact hV.mul ((stripInsertion_differentiable spectralWeightTwo_integrable a hz).mul
      (stripInsertion_differentiable spectralWeightTwo_integrable b hz))

private theorem vertexProduct_left {c : VertexProduct} (hc : c.Valid) {z : ℂ}
    (hz : |z.im|≤6/5) (hp : z.re≤0) :
    ‖stripVertexProduct c z‖ ≤ 50000*(1+|z.re|)*Real.exp z.re := by
  have hf := stripVertexBase_bound hz
  have hE : Real.exp (2*z.re) ≤ 1 := by simpa using Real.exp_le_exp.mpr (show 2*z.re ≤ 0 by linarith)
  cases c with
  | Q a =>
    have hQ := (norm_stripFour_le a hz).trans (mul_le_mul_of_nonneg_left (q_left hc) (by norm_num : (0:ℝ) ≤ 4))
    unfold stripVertexProduct
    rw [norm_mul]
    calc
      _ ≤ (3010*(1+|z.re|)*Real.exp (-z.re))*(4*Real.exp (2*z.re)) := by gcongr
      _ = 12040*(1+|z.re|)*Real.exp z.re := by rw [Real.exp_neg]; rw [show Real.exp (2*z.re)=Real.exp z.re^2 by simpa using Real.exp_nat_mul z.re 2]; field_simp <;> norm_num
      _ ≤ _ := by gcongr <;> norm_num
  | PP a b =>
    have ha : a ∈ Icc 0 1 := hc.1
    have hb : b ∈ Icc 0 1 := hc.2
    have hP := (norm_stripTwo_le a hz).trans (mul_le_mul_of_nonneg_left (p_left ha) (by norm_num : (0:ℝ) ≤ 4))
    have hP' := (norm_stripTwo_le b hz).trans (mul_le_mul_of_nonneg_left (p_left hb) (by norm_num : (0:ℝ) ≤ 4))
    have hP2 : ‖stripInsertion spectralWeightTwo b z‖ ≤ 4*1 := hP'.trans (mul_le_mul_of_nonneg_left hE (by norm_num))
    unfold stripVertexProduct
    rw [norm_mul,norm_mul]
    calc
      _ ≤ (3010*(1+|z.re|)*Real.exp (-z.re))*(4*Real.exp (2*z.re)*(4*1)) := by gcongr
      _ = 48160*(1+|z.re|)*Real.exp z.re := by rw [Real.exp_neg,show Real.exp (2*z.re)=Real.exp z.re^2 by simpa using Real.exp_nat_mul z.re 2]; field_simp <;> norm_num
      _ ≤ _ := by gcongr <;> norm_num

private theorem vertexProduct_right {c : VertexProduct} (hc : c.Valid) {z : ℂ}
    (hz : |z.im|≤6/5) (hp : 0≤z.re) :
    ‖stripVertexProduct c z‖ ≤ 100000000*Real.exp (-z.re/2) := by
  have hf := stripVertexBase_bound hz
  rw [abs_of_nonneg hp] at hf
  cases c with
  | Q a =>
    have hQ := (norm_stripFour_le a hz).trans (mul_le_mul_of_nonneg_left (q_right hc) (by norm_num : (0:ℝ) ≤ 4))
    unfold stripVertexProduct
    rw [norm_mul]
    have hpoly : 1+z.re ≤ 4*Real.exp (z.re/4) := by linarith [Real.add_one_le_exp (z.re/4)]
    have hf' : ‖stripVertexBase z‖ ≤ 3010*(4*Real.exp (z.re/4))*Real.exp (-z.re) := hf.trans (by gcongr)
    calc
      _ ≤ (3010*(4*Real.exp (z.re/4))*Real.exp (-z.re))*(4*(768*Real.exp (z.re/4))) := by gcongr
      _ = 36986880*Real.exp (-z.re/2) := by
        rw [show 3010*(4*Real.exp (z.re/4))*Real.exp (-z.re)*(4*(768*Real.exp (z.re/4))) =
          36986880*(Real.exp (z.re/4)*Real.exp (-z.re)*Real.exp (z.re/4)) by ring, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := by gcongr <;> norm_num
  | PP a b =>
    have ha : a ∈ Icc 0 1 := hc.1
    have hb : b ∈ Icc 0 1 := hc.2
    have hP := (norm_stripTwo_le a hz).trans (mul_le_mul_of_nonneg_left (p_log ha hp) (by norm_num : (0:ℝ) ≤ 4))
    have hP' := (norm_stripTwo_le b hz).trans (mul_le_mul_of_nonneg_left (p_log hb hp) (by norm_num : (0:ℝ) ≤ 4))
    have hpoly : 1+z.re ≤ 6*Real.exp (z.re/6) := by linarith [Real.add_one_le_exp (z.re/6)]
    have hf' : ‖stripVertexBase z‖ ≤ 3010*(6*Real.exp (z.re/6))*Real.exp (-z.re) := hf.trans (by gcongr)
    have hP2 := hP.trans (mul_le_mul_of_nonneg_left hpoly (by norm_num : (0:ℝ) ≤ 4))
    have hP3 := hP'.trans (mul_le_mul_of_nonneg_left hpoly (by norm_num : (0:ℝ) ≤ 4))
    unfold stripVertexProduct
    rw [norm_mul,norm_mul]
    calc
      _ ≤ 3010*(6*Real.exp (z.re/6))*Real.exp (-z.re)*(4*(6*Real.exp (z.re/6))*(4*(6*Real.exp (z.re/6)))) := by gcongr
      _ = 10402560*Real.exp (-z.re/2) := by
        rw [show 3010*(6*Real.exp (z.re/6))*Real.exp (-z.re)*(4*(6*Real.exp (z.re/6))*(4*(6*Real.exp (z.re/6)))) =
          10402560*(Real.exp (z.re/6)*Real.exp (-z.re)*Real.exp (z.re/6)*Real.exp (z.re/6)) by ring,
          ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := by gcongr <;> norm_num

/-- A shared integrable strip majorant. -/
def vertexMajorant (p : ℝ) : ℝ := 100000000*Real.exp (-|p|/2)

private theorem vertexMajorant_integrable : Integrable vertexMajorant := by
  rw [← integrableOn_univ,← Iic_union_Ioi (a := (0:ℝ)),integrableOn_union]
  constructor
  · refine ((integrableOn_exp_mul_Iic (a := 1/2) (by norm_num) 0).const_mul 100000000).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    unfold vertexMajorant
    rw [abs_of_nonpos hx,neg_neg]
    ring
  · refine ((integrableOn_exp_mul_Ioi (a := -1/2) (by norm_num) 0).const_mul 100000000).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    unfold vertexMajorant
    rw [abs_of_nonneg hx.le]
    ring

private theorem vertexMajorant_decay : ∃ b:ℝ, 1<b ∧ vertexMajorant =O[cocompact ℝ] fun x => |x|^(-b) := by
  refine ⟨2,by norm_num,Asymptotics.IsBigO.of_bound 800000000 ?_⟩
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop 1] with x hx
  rw [Real.norm_eq_abs] at hx
  have hpos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ |x|/2 by positivity)
  unfold vertexMajorant
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_neg (abs_nonneg x),
    Real.norm_of_nonneg (by positivity),show -|x|/2=-(|x|/2) by ring,Real.exp_neg,
    ← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity),Real.rpow_two]
  have h' : |x|^2 ≤ 8*Real.exp (|x|/2) := by nlinarith [abs_nonneg x]
  calc
    _ ≤ 100000000*(8*Real.exp (|x|/2)) := mul_le_mul_of_nonneg_left h' (by norm_num)
    _ = _ := by ring

/-- The holomorphic signed product meets the strip theorem hypotheses. -/
theorem vertexProduct_stripBound {c : VertexProduct} (hc : c.Valid) :
    StripBound (stripVertexProduct c) (11/10) vertexMajorant where
  nonneg := by norm_num
  cont := fun z hz => (stripVertexProduct_diff c (by change |z.im|≤11/10 at hz; linarith)).continuousAt.continuousWithinAt
  diff := fun z hz => (stripVertexProduct_diff c (by change |z.im|<11/10 at hz; linarith)).differentiableWithinAt
  bound := by
    intro z hz
    have hz' : |z.im| ≤ 6/5 := by linarith
    unfold vertexMajorant
    rcases le_or_gt z.re 0 with hp|hp
    · refine (vertexProduct_left hc hz' hp).trans ?_
      rw [abs_of_nonpos hp, neg_neg]
      have h : 1+ -z.re ≤ 2*Real.exp (-z.re/2) := by linarith [Real.add_one_le_exp (-z.re/2)]
      calc
        _ ≤ 50000*(2*Real.exp (-z.re/2))*Real.exp z.re := by gcongr
        _ = 100000*Real.exp (z.re/2) := by
          rw [show 50000*(2*Real.exp (-z.re/2))*Real.exp z.re = 100000*(Real.exp (-z.re/2)*Real.exp z.re) by ring,← Real.exp_add]
          congr 2
          ring
        _ ≤ _ := by gcongr <;> norm_num
    · rw [abs_of_nonneg hp.le]
      exact vertexProduct_right hc hz' hp.le
  integrable := vertexMajorant_integrable
  decay := vertexMajorant_decay

private theorem vertexBase_real_bound (p : ℝ) :
    ‖stripVertexBase (p:ℂ)‖ ≤ 50*(2+|p|)*Real.exp (-p) := by
  have hs : innerStrip (p:ℂ) := by unfold innerStrip; norm_num
  have hc : logistic p ∈ Ioo 0 1 := logistic_mem p
  have hw : 1-logistic p ∈ Ioo 0 1 := ⟨by linarith [hc.2],by linarith [hc.1]⟩
  have hlog : -Real.log (1-logistic p) ≤ 1+|p| := by
    rw [logistic_one_sub,one_div,Real.log_inv,neg_neg,Real.log_le_iff_le_exp (by positivity),Real.exp_add]
    have he := Real.exp_le_exp.mpr (le_abs_self p)
    have h1 : 1 ≤ Real.exp |p| := by simpa using Real.exp_le_exp.mpr (abs_nonneg p)
    nlinarith [Real.exp_one_gt_two,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr Real.exp_one_gt_two.le)]
  have hK : ‖complexKernM (complementC (p:ℂ))‖ ≤ 21*(2+|p|) := by
    rw [complementC_real,complexKernM_real hw,norm_real,Real.norm_eq_abs]
    linarith [abs_kernM_le hw]
  have hv := (velocityC_bounds hs).1.le
  have hW := complementC_bounds hs
  have hw1 := hW.1.le
  have hw2 : ‖complementC (p:ℂ)‖ ≤ Real.exp (-p) := by simpa only [ofReal_re] using hW.2
  have hP : ‖stripInsertion spectralWeightTwo 1 (p:ℂ)‖ ≤ Real.exp p := by
    rw [stripInsertion_two_real,norm_real,Real.norm_of_nonneg (bubble_nonneg _ hc)]
    exact p_le_exp (by norm_num)
  rw [stripVertexBase_eq hs]
  have h1 : ‖complementC (p:ℂ)/exp (p:ℂ)*complexKernM (complementC (p:ℂ))‖ ≤ 21*(2+|p|)*Real.exp (-p) := by
    rw [norm_mul,norm_div,norm_exp,ofReal_re]
    calc
      _ ≤ (1/Real.exp p)*(21*(2+|p|)) := by gcongr
      _ = _ := by rw [Real.exp_neg,one_div]; ring
  have h2 : ‖(23/18:ℂ)*velocityC (p:ℂ)*complementC (p:ℂ)‖ ≤ 2*Real.exp (-p) := by
    rw [norm_mul,norm_mul,show ‖(23/18:ℂ)‖=23/18 by norm_num]
    calc
      _ ≤ (23/18:ℝ)*1*Real.exp (-p) := by gcongr
      _ ≤ _ := by gcongr <;> norm_num
  have h3 : ‖2*velocityC (p:ℂ)*(complementC (p:ℂ))^2*stripInsertion spectralWeightTwo 1 (p:ℂ)‖ ≤ 2*Real.exp (-p) := by
    rw [norm_mul,norm_mul,norm_mul,norm_pow,show ‖(2:ℂ)‖=2 by norm_num]
    calc
      _ ≤ (2:ℝ)*1*Real.exp (-p)^2*Real.exp p := by gcongr
      _ = _ := by rw [Real.exp_neg]; field_simp
  refine (norm_sub_le_of_le (norm_sub_le_of_le h1 h2) h3).trans ?_
  nlinarith [mul_nonneg (abs_nonneg p) (Real.exp_pos (-p)).le, Real.exp_pos (-p)]

private theorem vertex_real_left {c : VertexProduct} (hc : c.Valid) {p : ℝ} (hp : p ≤ 0) :
    ‖stripVertexProduct c (p:ℂ)‖ ≤ 50*(2+|p|)*Real.exp p := by
  have hf := vertexBase_real_bound p
  have hE : Real.exp (2*p) ≤ 1 := by simpa using Real.exp_le_exp.mpr (show 2*p≤0 by linarith)
  cases c with
  | Q a =>
    unfold stripVertexProduct
    dsimp only
    rw [norm_mul,stripInsertion_four_real,norm_real,Real.norm_of_nonneg (polarization_nonneg _ (logistic_mem _))]
    calc
      _ ≤ (50*(2+|p|)*Real.exp (-p))*Real.exp (2*p) := mul_le_mul hf (q_left hc) (polarization_nonneg _ (logistic_mem _)) (by positivity)
      _ = _ := by rw [Real.exp_neg,show Real.exp (2*p)=Real.exp p^2 by simpa using Real.exp_nat_mul p 2]; field_simp
  | PP a b =>
    have ha : a ∈ Icc 0 1 := hc.1
    have hb : b ∈ Icc 0 1 := hc.2
    have hB := (p_left hb (p := p)).trans hE
    have hnA := bubble_nonneg a (logistic_mem p)
    have hnB := bubble_nonneg b (logistic_mem p)
    unfold stripVertexProduct
    rw [norm_mul,norm_mul,stripInsertion_two_real,stripInsertion_two_real,norm_real,norm_real,
      Real.norm_of_nonneg (bubble_nonneg _ (logistic_mem _)),Real.norm_of_nonneg (bubble_nonneg _ (logistic_mem _))]
    calc
      _ ≤ (50*(2+|p|)*Real.exp (-p))*(Real.exp (2*p)*1) := mul_le_mul hf (mul_le_mul (p_left ha) hB hnB (by positivity)) (mul_nonneg hnA hnB) (by positivity)
      _ = _ := by rw [Real.exp_neg,show Real.exp (2*p)=Real.exp p^2 by simpa using Real.exp_nat_mul p 2]; field_simp

private theorem q_sixteenth {a p : ℝ} (ha : a ∈ Icc 0 1) :
    polarization a (logistic p) ≤ 7680*Real.exp (p/16) := by
  unfold polarization
  have hw : 0 < 1-logistic p := by linarith [(logistic_mem p).2]
  refine (piHatFour_le_sixteenth (by positivity)).trans ?_
  rw [show Real.exp (p/16) = Real.exp p ^ (1/16:ℝ) by rw [Real.rpow_def_of_pos (Real.exp_pos p),Real.log_exp]; congr 1; ring]
  gcongr
  exact (photon_argument_le ha).2

private def rightEnvelope (x : ℝ) : ℝ := 26880000*Real.exp (-68/16)*Real.exp (-(7/8)*x)
private def leftEnvelope (x : ℝ) : ℝ := 3000*Real.exp (-29)*Real.exp (-x/2)

private theorem vertex_right_tail {c : VertexProduct} (hc : c.Valid) {p : ℝ} (hp : 68 ≤ p) :
    ‖stripVertexProduct c (p:ℂ)‖ ≤ rightEnvelope p := by
  have hp0 : 0 ≤ p := by linarith
  have hf := vertexBase_real_bound p
  rw [abs_of_nonneg hp0] at hf
  have hpoly (k : ℝ) (hk : 0 ≤ k) (hk' : 1 ≤ 70*k) :
      2+p ≤ 70*Real.exp (k*(p-68)) := by
    have h := Real.add_one_le_exp (k*(p-68))
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hk')]
  cases c with
  | Q a =>
    have hQ := q_sixteenth (p := p) hc
    have hf' : ‖stripVertexBase (p:ℂ)‖ ≤ 50*(70*Real.exp ((1/16)*(p-68)))*Real.exp (-p) := hf.trans (by gcongr; exact hpoly _ (by norm_num) (by norm_num))
    unfold stripVertexProduct
    dsimp only
    rw [norm_mul,stripInsertion_four_real,norm_real,Real.norm_of_nonneg (polarization_nonneg _ (logistic_mem _))]
    calc
      _ ≤ (50*(70*Real.exp ((1/16)*(p-68)))*Real.exp (-p))*(7680*Real.exp (p/16)) := mul_le_mul hf' hQ (polarization_nonneg _ (logistic_mem _)) (by positivity)
      _ = _ := by
        unfold rightEnvelope
        rw [show 50*(70*Real.exp ((1/16)*(p-68)))*Real.exp (-p)*(7680*Real.exp (p/16)) =
          26880000*(Real.exp ((1/16)*(p-68))*Real.exp (-p)*Real.exp (p/16)) by ring,
          ← Real.exp_add,← Real.exp_add]
        rw [show (1/16:ℝ)*(p-68)+ -p + p/16 = -68/16+(-(7/8)*p) by ring,Real.exp_add]
        ring
  | PP a b =>
    have ha : a ∈ Icc 0 1 := hc.1
    have hb : b ∈ Icc 0 1 := hc.2
    have h := hpoly (1/24) (by norm_num) (by norm_num)
    have hf' : ‖stripVertexBase (p:ℂ)‖ ≤ 50*(70*Real.exp ((1/24)*(p-68)))*Real.exp (-p) := hf.trans (by gcongr)
    have hP : bubble a (logistic p) ≤ 70*Real.exp ((1/24)*(p-68)) := (p_log ha hp0).trans (by linarith)
    have hP' : bubble b (logistic p) ≤ 70*Real.exp ((1/24)*(p-68)) := (p_log hb hp0).trans (by linarith)
    have hnA := bubble_nonneg a (logistic_mem p)
    have hnB := bubble_nonneg b (logistic_mem p)
    unfold stripVertexProduct
    rw [norm_mul,norm_mul,stripInsertion_two_real,stripInsertion_two_real,norm_real,norm_real,
      Real.norm_of_nonneg (bubble_nonneg _ (logistic_mem _)),Real.norm_of_nonneg (bubble_nonneg _ (logistic_mem _))]
    calc
      _ ≤ 50*(70*Real.exp ((1/24)*(p-68)))*Real.exp (-p)*
          (70*Real.exp ((1/24)*(p-68))*(70*Real.exp ((1/24)*(p-68)))) :=
        mul_le_mul hf' (mul_le_mul hP hP' hnB (by positivity)) (mul_nonneg hnA hnB) (by positivity)
      _ = 17150000*Real.exp (-68/8)*Real.exp (-(7/8)*p) := by
        rw [show 50*(70*Real.exp ((1/24)*(p-68)))*Real.exp (-p)*
          (70*Real.exp ((1/24)*(p-68))*(70*Real.exp ((1/24)*(p-68)))) =
          17150000*(Real.exp ((1/24)*(p-68))*Real.exp (-p)*Real.exp ((1/24)*(p-68))*Real.exp ((1/24)*(p-68))) by ring,
          ← Real.exp_add,← Real.exp_add,← Real.exp_add]
        rw [show (1/24:ℝ)*(p-68)+ -p +1/24*(p-68)+1/24*(p-68) = -68/8+(-(7/8)*p) by ring,Real.exp_add]
        ring
      _ ≤ _ := by
        unfold rightEnvelope
        exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) (Real.exp_le_exp.mpr (by norm_num : (-68/8:ℝ) ≤ -68/16)) (Real.exp_pos _).le (by norm_num)) (Real.exp_pos _).le

private theorem vertex_left_tail {c : VertexProduct} (hc : c.Valid) {p : ℝ} (hp : 58 ≤ p) :
    ‖stripVertexProduct c ((-p:ℝ):ℂ)‖ ≤ leftEnvelope p := by
  have h := vertex_real_left hc (p := -p) (by linarith)
  rw [abs_neg,abs_of_nonneg (by linarith : 0≤p)] at h
  have hpoly : 2+p ≤ 60*Real.exp ((p-58)/2) := by linarith [Real.add_one_le_exp ((p-58)/2)]
  refine h.trans ?_
  unfold leftEnvelope
  calc
    _ ≤ 50*(60*Real.exp ((p-58)/2))*Real.exp (-p) := by gcongr
    _ = _ := by
      rw [show 50*(60*Real.exp ((p-58)/2))*Real.exp (-p) =
        3000*(Real.exp ((p-58)/2)*Real.exp (-p)) by ring,← Real.exp_add]
      rw [show (p-58)/2+ -p = -29+ -p/2 by ring,Real.exp_add]
      ring

private theorem vertexMajorant_integral : ∫ x:ℝ, vertexMajorant x = 400000000 := by
  rw [← integral_add_compl measurableSet_Iic vertexMajorant_integrable,compl_Iic]
  have h1 : (∫ x in Iic (0:ℝ), vertexMajorant x) = 200000000 := by
    rw [show (∫ x in Iic (0:ℝ), vertexMajorant x) = ∫ x in Iic (0:ℝ), 100000000*Real.exp ((1/2)*x) by
      refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
      unfold vertexMajorant
      rw [abs_of_nonpos hx,neg_neg]
      ring,
      integral_const_mul,integral_exp_mul_Iic (by norm_num)]
    norm_num
  have h2 : (∫ x in Ioi (0:ℝ), vertexMajorant x) = 200000000 := by
    rw [show (∫ x in Ioi (0:ℝ), vertexMajorant x) = ∫ x in Ioi (0:ℝ), 100000000*Real.exp ((-1/2)*x) by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      unfold vertexMajorant
      rw [abs_of_nonneg hx.le]
      ring,
      integral_const_mul,integral_exp_mul_Ioi (by norm_num)]
    norm_num
  rw [h1,h2]
  norm_num

/-- The absolute error of either signed ordered product on the outer grid. -/
theorem vertex_rule_error {c : VertexProduct} (hc : c.Valid) :
    ‖finiteRule (stripVertexProduct c) (1/11) 638 748 -
      Complex.ofReal (∫ x in (0:ℝ)..1, vertexProduct c x)‖ ≤ 2e-20 := by
  have hr : (∫ p:ℝ, stripVertexProduct c (p:ℂ)) =
      Complex.ofReal (∫ x in (0:ℝ)..1, vertexProduct c x) := by
    rw [integral_logistic,← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ (stripVertexProduct_real c))
  have hanti : Antitone rightEnvelope := fun x y hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hanti' : Antitone leftEnvelope := fun x y hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hi : IntegrableOn rightEnvelope (Ioi ((1/11:ℝ)*748)) :=
    (integrableOn_exp_mul_Ioi (a := -(7/8)) (by norm_num) _).const_mul _
  have hi' : IntegrableOn leftEnvelope (Ioi ((1/11:ℝ)*638)) := by
    have h := (integrableOn_exp_mul_Ioi (a := -1/2) (by norm_num) ((1/11:ℝ)*638)).const_mul (3000*Real.exp (-29))
    refine h.congr ?_
    filter_upwards [] with x
    unfold leftEnvelope
    congr 2
    ring
  have he := finite_error (vertexProduct_stripBound hc) (by norm_num) (s := 1/11) (by norm_num)
    (hanti.antitoneOn _) hi (fun p hp => vertex_right_tail hc (by change (1/11:ℝ)*748 < p at hp; linarith))
    (hanti'.antitoneOn _) hi' (fun p hp => vertex_left_tail hc (by change (1/11:ℝ)*638 < p at hp; linarith))
  rw [hr,vertexMajorant_integral] at he
  have hT : (1/11:ℝ)*748=68 := by norm_num
  have hT' : (1/11:ℝ)*638=58 := by norm_num
  simp only [Nat.cast_ofNat,hT,hT'] at he
  have hG : (∫ x in Ioi (68:ℝ), rightEnvelope x) = 30720000*Real.exp (-63.75) := by
    unfold rightEnvelope
    rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num)]
    norm_num
    rw [show Real.exp (-(255/4):ℝ) = Real.exp (-(17/4))*Real.exp (-(119/2)) by rw [← Real.exp_add]; norm_num]
    ring
  have hG' : (∫ x in Ioi (58:ℝ), leftEnvelope x) = 6000*Real.exp (-58) := by
    unfold leftEnvelope
    rw [show (∫ x in Ioi (58:ℝ), 3000*Real.exp (-29)*Real.exp (-x/2)) =
        ∫ x in Ioi (58:ℝ), 3000*Real.exp (-29)*Real.exp ((-1/2)*x) by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [show -x/2=(-1/2)*x by ring],
      integral_const_mul,integral_exp_mul_Ioi (by norm_num)]
    norm_num
    rw [show Real.exp (-58:ℝ)=Real.exp (-29)*Real.exp (-29) by rw [← Real.exp_add]; norm_num]
    ring
  rw [hG,hG'] at he
  have hexp (n:ℕ) : (2.718:ℝ)^n ≤ Real.exp n := by
    rw [← mul_one (n:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n
  have hbig : (2.718:ℝ)^76 ≤ Real.exp (2*Real.pi*(11/10)/(1/11)) :=
    (hexp 76).trans (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_d4]))
  have hA : 2*400000000/(Real.exp (2*Real.pi*(11/10)/(1/11))-1) ≤ 1e-22 := by
    have hh : 0 < Real.exp (2*Real.pi*(11/10)/(1/11))-1 := by
      have : (1:ℝ) < 2.718^76 := by norm_num
      linarith
    rw [div_le_iff₀ hh]
    norm_num at hbig ⊢
    linarith
  have hB : 30720000*Real.exp (-63.75) ≤ 15e-21 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have h := (hexp 63).trans (Real.exp_le_exp.mpr (by norm_num : (63:ℝ)≤63.75))
    norm_num at h ⊢
    linarith
  have hC : 6000*Real.exp (-58) ≤ 1e-21 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have h := hexp 58
    norm_num at h ⊢
    linarith
  exact he.trans (by linarith)


end
end QED.FourLoop.MuonTau
end
