/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Forms
public import QED.FourLoop.SetTwo.ResolventDetermine
public import QED.FourLoop.SetTwo.OneMarkTransfer
public import QED.FourLoop.SetTwo.SpectraZero
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The two insertion functions

The regulated photon line with its insertion is `-I q(K)` times the transverse tensor, with
`q = f · light²` for the fourth-order polarization `f`, and `q = (α π₁)² K light³` for two
second-order ones. Both decay like `|K|⁻³` on the analyticity zone.
-/

@[expose] public section
open QED.WickModel QED.OrderNine
namespace QED.FourLoop.Shares
open QED.ChainPilot QED.ChainPilot.Marked QED.ChainPilot.Marked.Coil
open Mixed (Piece Id Duo Ends)
open Complex QED.Dirac QED.ChainProof.RepsIntBB QED.PowerCounting MeasureTheory Filter Topology
open QED.Numerical.Level (cleared)
open Panel (low high)
open Tube (oneLoop strip tensor)
open Tube.Second (value)
open Panel.Ports.Single (zone Valid)
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Same.Folded (profileAt)
open QED.TwoLoop.UnitVPLink (photonD)
open QED.ChainProof.SetCRegDisp
noncomputable section

variable {P : Params} {D : Ct} {f q : ℂ → ℂ} {K a c : ℝ} {z : ℂ}

theorem pole_low (ha : 0 < a) :
    ∃ C ≥ 0, ∀ z ∈ cone, z+(a:ℂ) ≠ 0 ∧ (1+‖z‖)*‖(z+(a:ℂ))⁻¹‖ ≤ C := by
  refine ⟨3/a+4,by positivity,fun z hz => ?_⟩
  have h1 : QFT.Fold.Extension.height (z+(a:ℂ)) ≤ 3*‖z+(a:ℂ)‖ := by
    unfold QFT.Fold.Extension.height
    linarith [Complex.re_le_norm (z+(a:ℂ)),neg_le_abs (z+(a:ℂ)).im,abs_im_le_norm (z+(a:ℂ))]
  have h2 : QFT.Fold.Extension.height (z+(a:ℂ)) = QFT.Fold.Extension.height z+a := by
    simp only [QFT.Fold.Extension.height,add_re,add_im,ofReal_re,ofReal_im]
    ring
  have hz' : 0 ≤ QFT.Fold.Extension.height z := hz
  have h3 : a/3 ≤ ‖z+(a:ℂ)‖ := by linarith
  have h4 : 0 < ‖z+(a:ℂ)‖ := lt_of_lt_of_le (by positivity) h3
  refine ⟨norm_pos_iff.mp h4,?_⟩
  have h5 : ‖z‖ ≤ ‖z+(a:ℂ)‖+a := by
    have := norm_sub_le (z+(a:ℂ)) (a:ℂ)
    rwa [add_sub_cancel_right,norm_real,Real.norm_of_nonneg ha.le] at this
  rw [norm_inv,← div_eq_mul_inv,div_le_iff₀ h4]
  have h6 : 1 ≤ 3/a*‖z+(a:ℂ)‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith
  linarith

theorem light_low (hp : Regulated P) :
    AnalyticOnNhd ℂ (light P) cone ∧
      ∃ C ≥ 0, ∀ z ∈ cone, ‖light P z‖*(1+‖z‖)^2 ≤ C := by
  obtain ⟨A,hA,ha⟩ := pole_low (pow_pos hp.hγ 2)
  obtain ⟨B,hB,hb⟩ := pole_low (pow_pos hp.hΛ 2)
  push_cast at ha hb
  constructor
  · intro z hz
    exact ((analyticAt_id.add analyticAt_const).inv (ha z hz).1).sub
      ((analyticAt_id.add analyticAt_const).inv (hb z hz).1)
  refine ⟨‖(P.Λ:ℂ)^2-P.mγ^2‖*(A*B),by positivity,fun z hz => ?_⟩
  obtain ⟨na,la⟩ := ha z hz
  obtain ⟨nb,lb⟩ := hb z hz
  have he : light P z = ((P.Λ:ℂ)^2-P.mγ^2)*((z+(P.mγ:ℂ)^2)⁻¹*(z+(P.Λ:ℂ)^2)⁻¹) := by
    rw [light]
    field_simp
    ring
  rw [he,norm_mul,norm_mul]
  calc _ = ‖(P.Λ:ℂ)^2-P.mγ^2‖*(((1+‖z‖)*‖(z+(P.mγ:ℂ)^2)⁻¹‖)*((1+‖z‖)*‖(z+(P.Λ:ℂ)^2)⁻¹‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul la lb (by positivity) hA) (norm_nonneg _)

/-- The insertion function of the families of group II(a). -/
def insertA (P : Params) (f : ℂ → ℂ) (z : ℂ) : ℂ := f z*light P z^2

/-- The continued second-order polarization. -/
def unit (P : Params) (z : ℂ) : ℂ :=
  Panel.Photon.alpha P*QFT.Fold.Extension.one (profileAt P) (z/(P.m:ℂ)^2)

/-- The insertion function of the families of group II(c). -/
def insertC (P : Params) (z : ℂ) : ℂ := unit P z^2*light P z^3*z

theorem tameA (hp : Regulated P) (h : Valid P f) : Tame (insertA P f) := by
  have ht := Tube.Second.threshold_pos hp
  obtain ⟨hl,C,hC,hc⟩ := light_low hp
  obtain ⟨B,hB,hb⟩ := h.1.growth ht
  refine ⟨((h.1.holomorphic ht).mono (cone_zone hp)).mul (hl.pow 2),B*C^2,
    by positivity,fun z hz => ?_⟩
  have h1 := hb z (cone_zone hp hz)
  rw [pow_one] at h1
  have h2 := pow_le_pow_left₀ (by positivity) (hc z hz) 2
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hz0 : 0 < 1+‖z‖ := by positivity
  refine le_of_mul_le_mul_right ?_ hz0
  rw [insertA,norm_mul,norm_pow]
  calc _ = ‖f z‖*(‖light P z‖*(1+‖z‖)^2)^2 := by ring
    _ ≤ _ := h3
    _ = _ := by ring

theorem unit_low (hp : Regulated P) :
    AnalyticOnNhd ℂ (unit P) cone ∧ ∃ C ≥ 0, ∀ z ∈ cone, ‖unit P z‖ ≤ C*(1+‖z‖) := by
  have hm := hp.hm
  have hs := Panel.Photon.suitable hp
  have hr (z : ℂ) (hz : z ∈ cone) : z/(P.m:ℂ)^2 ∈ QFT.Fold.Extension.region := by
    have he : QFT.Fold.Extension.height (z/(P.m:ℂ)^2) = QFT.Fold.Extension.height z/P.m^2 := by
      rw [← ofReal_pow,QFT.Fold.Extension.height,QFT.Fold.Extension.height,div_ofReal_re,
        div_ofReal_im]
      ring
    have hz' : 0 ≤ QFT.Fold.Extension.height z := hz
    change -1 < QFT.Fold.Extension.height _
    rw [he,lt_div_iff₀ (by positivity)]
    have := pow_pos hm 2
    linarith
  constructor
  · intro z hz
    exact analyticAt_const.mul ((QFT.Fold.Extension.analytic_one hs _ (hr z hz)).comp
      (f:=fun z : ℂ => z/(P.m:ℂ)^2) (analyticAt_id.div_const))
  let S := ∫ x, |QFT.Fold.Extension.simple (profileAt P) x| ∂QFT.Corner.μ
  have hS : 0 ≤ S := integral_nonneg fun _ => abs_nonneg _
  refine ⟨‖(Panel.Photon.alpha P:ℂ)‖*(S*(P.m^2)⁻¹),by positivity,fun z hz => ?_⟩
  have hb : ‖QFT.Fold.Extension.one (profileAt P) (z/(P.m:ℂ)^2)‖ ≤ S*‖z/(P.m:ℂ)^2‖ := by
    have hi := QFT.Fold.Extension.simple_int hs
    rw [QFT.Fold.Extension.one,QFT.Fold.Extension.sum]
    refine (norm_integral_le_of_norm_le (hi.abs.mul_const ‖z/(P.m:ℂ)^2‖) ?_).trans_eq
      (integral_mul_const _ _)
    filter_upwards [QFT.Corner.inside] with x hx
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (QFT.Fold.Extension.frac_le (hr z hz) hx) (abs_nonneg _)
  rw [unit,norm_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left (hb.trans ?_) (norm_nonneg _)
  rw [norm_div,norm_pow,norm_real,Real.norm_of_nonneg hm.le,div_eq_mul_inv]
  have : 0 ≤ S*(P.m^2)⁻¹ := by positivity
  nlinarith

theorem tameC (hp : Regulated P) : Tame (insertC P) := by
  obtain ⟨hl,C,hC,hc⟩ := light_low hp
  obtain ⟨hu,B,hB,hb⟩ := unit_low hp
  refine ⟨((hu.pow 2).mul (hl.pow 3)).mul analyticOnNhd_id,B^2*C^3,by positivity,
    fun z hz => ?_⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hb z hz) 2
  have h2 := pow_le_pow_left₀ (by positivity) (hc z hz) 3
  have h3 := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
    (le_add_of_nonneg_left zero_le_one : ‖z‖ ≤ 1+‖z‖) (norm_nonneg z) (by positivity)
  have hz0 : 0 < 1+‖z‖ := by positivity
  refine le_of_mul_le_mul_right ?_ (pow_pos hz0 3)
  rw [insertC,norm_mul,norm_mul,norm_pow,norm_pow]
  calc _ = ‖unit P z‖^2*(‖light P z‖*(1+‖z‖)^2)^3*‖z‖ := by ring
    _ ≤ _ := h3
    _ = _ := by ring

/-! ### The photon lines -/

theorem link_second (hp : Physical P) (hd : lower P D) (h : Valid P f) (x : E 1) (b : Duo) :
    high (value P D 0) (along x) b =
      I*f (dotC (along x) (along x))*tensor (along x) b := by
  have hz : zeta*x 0 0 ∈ strip (Tube.Second.threshold P) := by
    have h := Tube.in_strip (m:=Tube.Second.threshold P) (t:=x 0 0) (s:=0)
      (by simpa using half_pos (Tube.Second.threshold_pos hp.toRegulated))
    simpa using h
  rw [along_eq]
  exact (Tube.Second.boundary hp hd).unique (h.1.boundary hp.toRegulated h.2) hp.toRegulated hz _ b

theorem dressedA (hp : Physical P) (hd : lower P D) (h : Valid P f) :
    Dressed (once P (high (value P D 0))) (insertA P f) := by
  intro x b
  rw [once_eq (link_second hp hd h x),insertA]
  field_simp
  rw [I_sq]
  ring

theorem link_first (hp : Physical P) (hd : lower P D) (x : E 1) (b : Duo) :
    low (oneLoop P D) (along x) b =
      I*unit P (dotC (along x) (along x))*tensor (along x) b := by
  have hz : zeta*((-(x 0 0):ℝ):ℂ) ∈ strip P.m := by
    have h := Tube.in_strip (m:=P.m) (t:=-(x 0 0)) (s:=0) (by simpa using half_pos hp.hm)
    simpa using h
  have he : along x = -(mk (zeta*((-(x 0 0):ℝ):ℂ)) (-(Fin.tail (x 0)))) := by
    rw [along_eq,mk_neg,neg_neg]
    push_cast
    rw [mul_neg,neg_neg]
  rw [he,Panel.Photon.any_energy hp hd b hz,Panel.Photon.vp,unit,Panel.Photon.scalar,
    Panel.Photon.scale,Panel.Photon.dot_neg,Panel.Photon.tensor_neg]
  ring

theorem dressedC (hp : Physical P) (hd : lower P D) :
    Dressed (twice P (low (oneLoop P D))) (insertC P) := by
  intro x b
  rw [twice_eq (link_first hp hd x),insertC]
  field_simp
  rw [I_sq]
  ring

/-! ### Values on the positive axis -/

theorem light_real (P : Params) (K : ℝ) : light P K = ((photonD P.mγ P.Λ K:ℝ):ℂ) := by
  rw [light,photonD]
  push_cast
  simp only [one_div]

theorem units_ne (hp : Regulated P) : Panel.Ports.Single.units P ≠ 0 := by
  have := hp.he
  unfold Panel.Ports.Single.units
  positivity

theorem realA (hp : Physical P) (h : Valid P f) (K : ℝ) (hK : 0 < K) :
    (K:ℂ)*insertA P f K = (((Panel.Ports.Single.units P)⁻¹*Panel.Ports.Single.line P K:ℝ):ℂ) := by
  have hu := units_ne hp.toRegulated
  have hz : -(Tube.Second.threshold P^2) < K :=
    (neg_lt_zero.mpr (pow_pos (Tube.Second.threshold_pos hp.toRegulated) 2)).trans hK
  have hf := h.2 K hz
  have hr := Panel.Ports.Single.Resolvent.real_axis hp h K hK
  rw [hf] at hr
  rw [insertA,light_real,hf,← hr,Panel.Ports.Single.line,inv_mul_cancel_left₀ hu,
    QED.ChainProof.SetANestedAt.setAR,
    ite_eq_left hK]
  unfold Tube.Second.form
  push_cast
  ring

theorem realC (hp : Physical P) (hd : lower P D) (K : ℝ) (hK : 0 < K) :
    (K:ℂ)*insertC P K = (((Panel.Ports.Single.units P)⁻¹*
      (K^2*KS.bubble P P K^2*photonD P.mγ P.Λ K^3):ℝ):ℂ) := by
  have he : (K:ℂ)/(P.m:ℂ)^2 = ((K/P.m^2:ℝ):ℂ) := by push_cast; rfl
  have hu : (Panel.Ports.Single.units P)⁻¹ = (P.e^2/(4*Real.pi^2))^2 := by
    rw [Panel.Ports.Single.units,inv_div]
    ring
  rw [insertC,unit,light_real,he,QFT.Fold.Extension.one_real,
    Panel.Photon.scaled hp hd hK.le,Panel.Photon.alpha,hu]
  push_cast
  ring

theorem tame_int (hq : Tame q) (hc : c ≠ 0) {R : ℝ → ℝ}
    (hR : ∀ K : ℝ, 0 < K → (K:ℂ)*q K = ((c*R K:ℝ):ℂ)) : IntegrableOn R (Set.Ioi 0) := by
  obtain ⟨B,hB,hb⟩ := hq.bound
  have he : Set.EqOn (fun K : ℝ => c⁻¹*((K:ℂ)*q ((max K 0:ℝ):ℂ)).re) R (Set.Ioi 0) := by
    intro K hK
    have hK' : 0 < K := hK
    simp only
    rw [max_eq_left hK'.le,hR K hK',ofReal_re,inv_mul_cancel_left₀ hc]
  have hm : Continuous fun K : ℝ => c⁻¹*((K:ℂ)*q ((max K 0:ℝ):ℂ)).re := by
    exact continuous_const.mul (continuous_re.comp (continuous_ofReal.mul (cut_cont hq)))
  refine IntegrableOn.congr_fun ?_ he measurableSet_Ioi
  have hj : Integrable fun K : ℝ => |c⁻¹| * (B * (1+‖K‖)^(-2:ℝ)) :=
    ((integrable_one_add_norm (by simp)).const_mul B).const_mul _
  refine hj.integrableOn.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with K hK
  have hK' : 0 < K := hK
  have h1 := hb K (real_cone hK'.le)
  rw [norm_real] at h1
  have h2 : 0 < 1+‖K‖ := by positivity
  rw [max_eq_left hK'.le,norm_mul,Real.norm_eq_abs c⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_real,Real.rpow_neg h2.le,← div_eq_mul_inv,
    show (1+‖K‖)^(2:ℝ) = (1+‖K‖)^2 by exact_mod_cast Real.rpow_natCast (1+‖K‖) 2,
    le_div_iff₀ (by positivity)]
  calc _ = ‖q K‖*(1+‖K‖)^2*‖K‖ := by ring
    _ ≤ ‖q K‖*(1+‖K‖)^2*(1+‖K‖) := by gcongr; linarith
    _ = _ := by ring
    _ ≤ B := h1

end
end QED.FourLoop.Shares
end
