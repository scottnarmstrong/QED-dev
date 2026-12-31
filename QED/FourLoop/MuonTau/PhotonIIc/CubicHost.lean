module

public import QED.FourLoop.MuonTau.PhotonIIc.Pole

/-! The third propagator as a closed linear rule on the spectral test functions. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Complex Metric

namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame

open WickModel (Params)
open KS (Physical)
open OrderNine
open ChainProof.SetCRegDisp
open TwoLoop.UnitVPLink (photonD)

variable {P : Params} {f g : ℂ → ℂ} {B s T : ℝ} {z : ℂ}

/-- The extra adjacent photon factor in physical units. -/
def mark (P : Params) (x : ℝ) :=
  max x 0 * photonD P.mγ P.Λ (max x 0)

def radialThree (P : Params) (f : ℂ → ℂ) (x : ℝ) :=
  radial P f x * mark P x

def fieldThree (P : Params) (f : ℂ → ℂ) (z : ℂ) :=
  field P f z * (z * photon P z)

theorem radialThree_axis (hp : Regulated P) (f : ℂ → ℂ) :
    EqOn (along (fieldThree P f)) (normalize P (radialThree P f)) (Ioi 0) := by
  intro s hs
  have hs' : 0 < s := hs
  have hm : 0 ≤ P.m^2*s := by positivity
  have he : mark P (P.m^2*s) = s * photonD (lo P) (hi P) s := by
    rw [mark, max_eq_left hm, scaleD hp]
    ring
  rw [along, fieldThree, photon_eq hp hs, ← ofReal_mul, re_mul_ofReal]
  change shape P f s * _ = _
  rw [scale_line hp f hs, normalize, normalize, radialThree, he]
  ring

def sizeThree (P : Params) (B : ℝ) := size P B * (2 * factor P)

theorem cubicCurve (hp : Regulated P) (hf : Test P B f)
    (ha : AnalyticOnNhd ℂ f (zone P)) :
    Curve (budget (opening P/8) (sizeThree P B)) (normalize P (radialThree P f)) := by
  have hr := opening_pos hp
  have hB := hf.positive
  have hfac : 0 ≤ factor P := by unfold factor; positivity
  have hsize : 0 ≤ size P B := by unfold size; positivity
  have h : Disks (opening P/8) (sizeThree P B) (fieldThree P f) := by
    refine ⟨by positivity, by unfold sizeThree; positivity, fun s hs z hz => ?_⟩
    have hn : Near P s z := hz
    have hph : AnalyticAt ℂ (photon P) z :=
      (analyticAt_const.div (analyticAt_id.add analyticAt_const)
        (hn.nz hp hs (opening_lo hp))).div (analyticAt_id.add analyticAt_const)
          (hn.nz hp hs (opening_hi hp))
    refine ⟨(hn.analytic hp hs ha).mul (analyticAt_id.mul hph), ?_⟩
    have hp' : 0 < 1+s := by positivity
    rw [fieldThree, norm_mul, norm_mul]
    calc
      _ ≤ size P B/(1+s)^2 * (2*(1+s) * (factor P/(1+s)^2)) :=
        mul_le_mul (hn.bound hp hs hf)
          (mul_le_mul (hn.norm hp hs) (hn.photon_bound hp hs) (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
      _ = (sizeThree P B/(1+s)^2)/(1+s) := by unfold sizeThree; field_simp
      _ ≤ _ := div_le_self (by unfold sizeThree; positivity) (by linarith)
  exact curve_congr h.curve (radialThree_axis hp f)

theorem cubicEnvelope (hp : Physical P) (hf : Test P B f) :
    Envelope (radialThree P f) (Single.cap P B) := by
  have h := hf.envelope hp.toRegulated
  refine ⟨h.nonneg, h.measurable.mul (by unfold mark photonD; fun_prop), fun x hx => ?_⟩
  have hb := Chain.ChainB.photonD_bounds hp.hγ hp.hL.le hx
  rw [radialThree, norm_mul, mark, max_eq_left hx, Real.norm_of_nonneg hb.1]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb.2).trans (h.decay x hx)

theorem radialThree_add (P : Params) (f g : ℂ → ℂ) :
    radialThree P (fun z => f z + g z) = radialThree P f + radialThree P g := by
  funext x
  simp only [radialThree, radial, Pi.add_apply, add_re, mul_add, add_mul]

theorem radialThree_scale (P : Params) (f : ℂ → ℂ) (c : ℝ) :
    radialThree P (fun z => c * f z) = c • radialThree P f := by
  funext x
  simp only [radialThree, radial, re_ofReal_mul, Pi.smul_apply, smul_eq_mul]
  ring

def cubicRead (P : Params) (f : ℂ → ℂ) := host P (radialThree P f)

theorem cubic_rule (hp : Physical P) : Resolvent.Rule P (cubicRead P) := by
  constructor
  · intro f g hf hg
    obtain ⟨B,hB⟩ := hf.1
    obtain ⟨C,hC⟩ := hg.1
    simp only [cubicRead, radialThree_add]
    exact host_add hp (cubicCurve hp.toRegulated hB hf.2) (cubicCurve hp.toRegulated hC hg.2)
      (cubicEnvelope hp hB) (cubicEnvelope hp hC)
  · intro f hf c
    obtain ⟨B,hB⟩ := hf.1
    simp only [cubicRead, radialThree_scale]
    exact host_scale hp (cubicCurve hp.toRegulated hB hf.2) c
  · intro Y f B h ha hb
    have hv := h.varies hp.toRegulated
    have hV : Varies (Single.cap P B) atTop (fun i => radialThree P (Y i)) (radialThree P f) :=
      ⟨h.bounded.mono fun _ hi => cubicEnvelope hp hi,
        fun x hx => (hv.pointwise x hx).mul_const (mark P x)⟩
    exact host_tendsto hp (cubicCurve hp.toRegulated h.limit ha)
      (h.bounded.mono fun i hi => cubicCurve hp.toRegulated hi (hb i)) hV

variable {R S : ℝ → ℝ}

/-- Common control for the real host at fixed regulators. -/
def LineControl (P : Params) (R : ℝ → ℝ) : Prop :=
  ∃ A B, Curve A (normalize P R) ∧ Envelope R B

theorem LineControl.add (h : LineControl P R) (k : LineControl P S) :
    LineControl P (R+S) := by
  obtain ⟨A,B,h₁,h₂⟩ := h
  obtain ⟨C,D,k₁,k₂⟩ := k
  exact ⟨_,_,normalize_add P R S ▸ (curve_add h₁ k₁), envelope_add h₂ k₂⟩

theorem LineControl.scale (h : LineControl P R) (c : ℝ) :
    LineControl P (c • R) := by
  obtain ⟨A,B,h₁,h₂⟩ := h
  exact ⟨_,_,normalize_scale P R c ▸ curve_scale h₁ c, envelope_scale h₂ c⟩

theorem LineControl.sub (h : LineControl P R) (k : LineControl P S) :
    LineControl P (R-S) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (k.scale (-1))

theorem LineControl.host_add (hp : Physical P) (h : LineControl P R) (k : LineControl P S) :
    host P (R+S) = host P R + host P S := by
  obtain ⟨A,B,h₁,h₂⟩ := h
  obtain ⟨C,D,k₁,k₂⟩ := k
  exact Frame.host_add hp h₁ k₁ h₂ k₂

theorem LineControl.host_scale (hp : Physical P) (h : LineControl P R) (c : ℝ) :
    host P (c • R) = c * host P R := by
  obtain ⟨A,B,h₁,h₂⟩ := h
  exact Frame.host_scale hp h₁ c

theorem LineControl.host_sub (hp : Physical P) (h : LineControl P R) (k : LineControl P S) :
    host P (R-S) = host P R - host P S := by
  rw [sub_eq_add_neg R S, ← neg_one_smul ℝ S, h.host_add hp (k.scale (-1)),
    k.host_scale hp (-1)]
  ring

theorem poleControl (hp : Regulated P) (hT : opening P ≤ T) :
    LineControl P (radial P (signal P T)) :=
  ⟨_,_,poleCurve hp hT,poleEnvelope hp hT⟩

theorem cubic_normalized_pole (hp : Physical P) (hs : 0 < s) :
    normalize P (radialThree P (signal P T)) s = Cubic.line3 1 (lo P) (hi P) T s := by
  have hm : 0 ≤ P.m^2*s := by positivity
  have he : mark P (P.m^2*s) = s * photonD (lo P) (hi P) s := by
    rw [mark, max_eq_left hm, scaleD hp.toRegulated]
    ring
  have hab : lo P ≤ hi P := div_le_div_of_nonneg_right hp.hL.le hp.hm.le
  rw [normalize, radialThree, ← mul_assoc, ← normalize,
    ← scale_line hp.toRegulated _ hs, shape_signal hp.toRegulated T hs, he,
    Cubic.original (lo_pos hp.toRegulated) hab hs.le, Same.Third.radial]
  ring

theorem cubic_line_extra (hp : Physical P) (hT : 0 < T)
    (ha : lo P ^ 2 ≠ T) (hb : hi P ^ 2 ≠ T) :
    radialThree P (signal P T) =
      (hi P ^ 2 / (hi P ^ 2 - T)) • (radial P (signal P T) - radial P (signal P (hi P ^ 2))) -
      (lo P ^ 2 / (lo P ^ 2 - T)) • (radial P (signal P T) - radial P (signal P (lo P ^ 2))) := by
  let R := (hi P ^ 2 / (hi P ^ 2 - T)) •
      (radial P (signal P T) - radial P (signal P (hi P ^ 2))) -
      (lo P ^ 2 / (lo P ^ 2 - T)) • (radial P (signal P T) - radial P (signal P (lo P ^ 2)))
  change radialThree P (signal P T) = R
  have hm := pow_ne_zero 2 hp.hm.ne'
  have hab : lo P ≤ hi P := div_le_div_of_nonneg_right hp.hL.le hp.hm.le
  have hn : EqOn (normalize P (radialThree P (signal P T))) (normalize P R) (Ioi 0) := by
    intro s hs
    rw [cubic_normalized_pole hp hs, Cubic.Sample.line_extra (lo_pos hp.toRegulated)
      hab hT ha hb hs]
    have he (t : ℝ) : normalize P (radial P (signal P t)) s =
        vpPhotonT 1 (lo P) (hi P) t s := by
      rw [← scale_line hp.toRegulated _ hs, shape_signal hp.toRegulated t hs]
    have hn (U V : ℝ → ℝ) : normalize P (U - V) = normalize P U - normalize P V := by
      funext x
      simp [normalize, mul_sub]
    simp only [R, hn, normalize_scale, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he,
      Cubic.Sample.extra]
  funext x
  by_cases hx : 0 < x
  · have h := hn (show 0 < x / P.m ^ 2 from by positivity)
    simp only [normalize, mul_div_cancel₀ _ hm] at h
    exact mul_left_cancel₀ hm h
  · simp [R, radialThree, radial, mark, max_eq_right (not_lt.mp hx)]

theorem cubic_pole (hp : Physical P) (hT : opening P ≤ T)
    (ha : lo P ^ 2 ≠ T) (hb : hi P ^ 2 ≠ T) :
    cubicRead P (signal P T) = Cubic.response P P.mγ P.Λ T := by
  have h := poleControl hp.toRegulated hT
  have h₁ := poleControl hp.toRegulated (opening_lo hp.toRegulated)
  have h₂ := poleControl hp.toRegulated (opening_hi hp.toRegulated)
  have hc := (h.sub h₂).scale (hi P ^ 2 / (hi P ^ 2 - T))
  have hd := (h.sub h₁).scale (lo P ^ 2 / (lo P ^ 2 - T))
  rw [cubicRead, cubic_line_extra hp ((opening_pos hp.toRegulated).trans_le hT) ha hb,
    hc.host_sub hp hd, (h.sub h₂).host_scale hp, (h.sub h₁).host_scale hp,
    h.host_sub hp h₂, h.host_sub hp h₁, quadratic_pole hp hT,
    quadratic_pole hp (opening_hi hp.toRegulated), quadratic_pole hp (opening_lo hp.toRegulated)]
  rfl

end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame

end

end
